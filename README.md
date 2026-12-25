# LeanOx

[![LeanOx — a red ox leaps across the skyline](cover/leanox-headboard.png)](blog/leanox.md)

LeanOx is an experimental implementation of Lean 4.37.0 in OxCaml, derived from [slean](https://github.com/vjeux/slean) and [Lean](https://github.com/leanprover/lean4). Its standalone parallel checker replays exports and compiled modules of Lean 4.37.0 and 4.38.0-rc1. The native frontend, module writer and compilers support a subset of Lean.

**[The LeanOx Guide](https://firstpair.org/read/leanox/)** · [The story behind LeanOx](blog/leanox.md) · [LeanOx in the Lean Kernel Arena](blog/leanox-0.3.3.md) · [Why OxCaml?](Why-LeanOx.md) · [Release notes](release/0.3.3.md) · [Benchmarks](BENCHMARKS.md)

## Goals

- **Implement the whole of Lean in OxCaml.** Extend native parsing, elaboration, tactics, kernel checking, compilation and runtime support until LeanOx can rebuild Lean and Mathlib from source.
- **Make parallelism useful from the start.** Share immutable terms, schedule independent declarations across cores and measure elapsed time and memory on reproducible workloads. Check that serial and parallel runs agree.
- **Make correctness independently testable.** Compare declarations with standard Lean, replay proofs in both kernels and test rejection of invalid inputs. Prove invariants in Lean, check them in LeanOx and connect the models to the executable.

## Download the parallel checker

**[Download LeanOx 0.3.3 for Apple Silicon and Linux](https://github.com/querygraph/leanox/releases/tag/v0.3.3)** · [Installation instructions](PREVIEW.md#install)

For checksum verification, download the named source asset `leanox-0.3.3.tar.gz`, the binary archive and its matching `.sha256` file. GitHub’s automatic source archives have different checksums. The macOS binary requires Homebrew GMP and lacks Developer ID signing and notarization. The Linux binaries, for x86-64 and ARM, require glibc 2.35 or later and GMP. On an Intel Mac, build from the source archive.

The package checks every declaration in the import closures of Lean 4.37.0's `Lean.olean` and of Mathlib's compiled modules with zero errors; see the [release notes](release/0.3.3.md) for counts and [benchmarks](BENCHMARKS.md#checking-mathlib) for timings. Full source compatibility and a proof of the executable’s correctness remain open. Use trusted inputs and continue checking proofs with standard Lean.

## Checker preview

See [PREVIEW.md](PREVIEW.md) for the rejection test and limitations. The experimental source frontend does not yet rebuild Lean, Lake or Mathlib. `make preview JOBS=8` creates a source archive and a macOS archive for the current CPU in `_build/preview`, tests a fresh extraction and writes SHA-256 checksums. Set `LEANOX_MAX_DOMAINS` to limit each Leanox process and generated program. Dune's build-job limit is separate.

## Build

The tested toolchain is the OxCaml `5.4.0+ox` opam switch with Dune 3.24.2, Yojson 2.2.2+ox and Zarith 1.14+ox1. The code uses immutable arrays, unboxed tuples and multicore domains. With the switch installed, run

```sh
opam install --switch=5.4.0+ox dune yojson zarith
make build
make test
make oracle
make prove-scheduler prove-arrays JOBS=8
```

Set `SWITCH` to use another OxCaml switch. The oracle tests require Python 3. The scheduler and array proofs, oracle tests and bootstrap frontend require the Lean toolchain pinned in `lean-toolchain`. Run the examples from this directory so elan selects it.

`make std-collections JOBS=4` rebuilds the basic hash set and tree set
modules and their `Std` imports with both Lean and the LeanOx IR runtime.
It uses the installed `Init`, compares messages and runs a stock Lean
client against each build. LeanOx then checks both generated roots.

For the checked native frontend, run `make std-collections AOT=1 JOBS=2`.
The same option works on the source bootstrap targets below. It changes
only the LeanOx compiler. The stock comparison and kernel checks stay
the same. The first build compiles the selected OxCaml units. Dune can
reuse unchanged units on consecutive checked builds. A full default
build clears those optional units but keeps the executable published
by `make ir-frontend`.

`make std-lemmas JOBS=4` extends this to the 47 modules through the
two sets' `Lemmas` and checks proofs about insertion and union.
`make std-sets JOBS=4` builds all 157 `Std` modules for the complete
set imports and tests iteration, equivalence and range queries.
`make bootstrap-sets JOBS=8` also rebuilds `Init` on both sides,
bringing the total to 825 source modules, and checks all three roots.
`make bootstrap-data JOBS=8` extends the build to all 882 modules
through `Std.Data`. A second client checks maps, byte slices and
signed number parsing. `make bootstrap-std JOBS=8` builds all 1,167
modules for `Init` and `Std`. A third client uses calendar arithmetic,
IPv4 and bit vectors. `make bootstrap-environment JOBS=8` extends this
to 1,209 modules through `Lean.Data.Json` and `Lean.Environment`.
A fourth client parses a Unicode name, updates a persistent map and
checks visibility of a kernel declaration.
`make bootstrap-lean-data JOBS=8` reaches 1,421 modules. The fifth
client checks UTF-8 byte offsets against LSP UTF-16 columns through a
JSON-RPC round trip and tests persistent name prefix lookup.
`make bootstrap-parser JOBS=8` extends this to 1,425 modules and
tests parsing, reprinting and rejection with a sixth client.
`make bootstrap-command JOBS=8` reaches 1,515 modules. Its seventh
client elaborates a definition and proves the result.
`make bootstrap-frontend JOBS=8` reaches 1,528 modules and checks
diagnostics and declaration visibility across incremental edits.
`make bootstrap-simp JOBS=8` reaches 1,574 modules and tests scoped
names and `simp only` on a goal and a hypothesis.
`make bootstrap-omega JOBS=8` reaches 1,595 modules. It also runs
`omega` with both frontends and compares the generated proofs of
chunk bounds, integer inequalities and modular arithmetic. A stock
Lean client uses an imported bound to split a 128-bit value into two
checked 64-bit halves.
`make bootstrap-declaration JOBS=8` reaches 1,696 modules. Both
frontends compile a mutually recursive leaf counter. Stock Lean
imports both results and uses the theorem about counting a pair.
`make bootstrap-deriving JOBS=8` reaches 1,713 modules and checks
derived equality, ordering, hashing and JSON on an inherited structure.
`make bootstrap-tactics JOBS=8` reaches 1,728 modules. It checks
induction, arithmetic simplification and extensionality, and runs
parallel metaprograms that share an initial goal.
`make bootstrap-bvdecide JOBS=8` reaches 1,924 modules. It checks
bit-vector proofs, a counterexample at unsigned overflow and the
axioms reported by stock Lean for both generated modules.
`make bootstrap-grind JOBS=8` reaches 2,014 modules. It compares
proofs about splitting a batch, identifying jobs and computing grid
offsets using `grind`.
`make bootstrap-all-tactics JOBS=8` reaches 2,178 modules through
`Lean.Elab.Tactic`. Its example proves that adding a valid cache
entry preserves the result of every job.
`make bootstrap-elab JOBS=8` reaches 2,232 modules and compiles the
[scheduler proof](proofs/Scheduler.lean) used by the OxCaml demo.
`make bootstrap-meta JOBS=8` reaches 2,241 modules and checks
that rewriting an expression under two binders preserves scope.
`make bootstrap-lean JOBS=8` reaches the full 2,419-module import
closure of `Lean`, including `Lean.Compiler` and `Lean.Server`.
A stock client imports a generated module, finds its compiled function
in Lean IR and checks its proof. A clean build with isolated imports
matched 212,738 declarations and all 288 example declarations.
All 19 stock clients and 43 uncached root checks passed.
The library build runs the pinned Lean frontend on LeanOx's IR runtime.
Once the library matches, the ten examples run on the rebuilt frontend
IR. The independent native source frontend still covers a subset.
Each bootstrap compares the ordered public and full declarations of every
generated module, including theorem proofs, against a stock source
build. Before the compiler uses the tree, a separate check compares
each library module's decoded IR, whether embedded or in a companion.
Allow more than an hour for a full bootstrap.
These tests require Python 3.9 or later.

Run `make bootstrap-shell JOBS=8` after `bootstrap-lean` to rebuild
the source shell from [Run.lean](tools/Run.lean) with the compared
frontend. The resulting shell compiles itself and the second shell
compiles LeanRoot directly. Both generations of the shell undergo
comparison of their logical declarations and executable IR. Stock
clients and uncached kernel replay check all three products. Set `STAGE1=DIR` to select a different verified
Lean tree. The test uses a temporary directory.

Run `make bootstrap-lean-stage2 JOBS=8` after `bootstrap-lean` to
recompile every library module using the compared compiler IR. To
select a different complete first stage, pass `STAGE1=DIR`. The driver
checks the pinned sources, toolchain, both sets of artifacts and exact
compiler IR membership. Keep that directory unchanged during the run.
LeanOx plans imports with its parallel OxCaml header parser and invokes
the selected compiler directly. Stock Lean still supplies the first
library seed and the comparison build. Run `dune build @test/bootstrap-headers`
to compare the planner with the pinned toolchain on every installed module.

`make bootstrap-lake JOBS=8 EXTEND=_build/bootstrap-lean` adds
165 modules through `Lake` and `LakeMain`. The client parses a library
target from TOML, tests a malformed configuration and runs the Lake
version command. Full source builds restrict the LeanOx frontend's
imports to its output tree. The executable IR used to run the
compiler has a separate search path.

Both full Lake builds and `make oracle` compare LakeMain on LeanOx
with stock Lake. Run just this test on installed IR with
`opam exec --switch=5.4.0+ox -- dune build --profile release @test/lake-cli`.
It checks dependency resolution, ambiguous imports, setup-file output
and a module archive. Each Lake also loads a compiled `lakefile.lean`
from the other and recompiles it after an edit. Package compilation
uses the installed Lean executable on both sides.

Use `@test/lake-codegen` to exercise postponed compilation. LeanOx
builds the initial shell from the selected compiler IR. LakeMain then launches LeanOx processes for
both elaboration and generation of IR and C. The comparison covers
a dependent pair of modules, reuse, stale output under `--no-build`,
selective regeneration and a stock Lean client. `bootstrap-toolchain`
also runs this comparison on its rebuilt IR.

Use `@test/lake-cache` with the same Dune command to check artifact
restoration in both directions. Each driver builds two versions of a
local dependency. The other restores the first after the build directory
is removed. The test also compares four `LAKE_PKG_URL_MAP` inputs.

Run `make bench-lake-import JOBS=8` to measure reading the library
and finalizing the environment for that Lean configuration. Each
sample starts a new interpreter. The probe alternates extension
loading off and on and checks the module and constant counts.
The reported phase times exclude IR linking and process startup.
A separate run lists the ten slowest extension callbacks registered
before import. For scoped extensions the control column times the
same traversal with identity conversion and a global entry counter.
The fraction counts global entries out of all entries.

`make bootstrap-toolchain JOBS=8 EXTEND=_build/bootstrap-lake` adds
`Lake.All`, `Lake.CLI`, `Lake.Load`, `LeanIR`, `Leanc`, `LeanChecker`
and `LeanExport`. It requires the source graph to match all 2,591 installed
module names in Lean 4.36.0. A stock Lean client imports the generated
LeanChecker and replays the declarations of the LeanRoot example.
The isolated build extended the 2,419-module Lean closure by 172 modules.
It matched all 224,237 library declarations including proofs, matched
288 declarations from ten examples and passed 21 stock clients and
50 uncached root checks. The executable comparison covers 420,936 IR
declarations across the same 2,591 modules, including the three tools
that store IR in their `.olean` files.
Omit `EXTEND` to build from scratch.

To extend a previous full-source comparison, run
`make bootstrap-all-tactics JOBS=8 EXTEND=_build/bootstrap-grind`.
The driver checks and copies the recorded library files, builds the
remaining modules and compares the complete library again. It reruns
examples, clients and kernel checks. Omit `EXTEND` to recompile every
module with the current LeanOx revision.

To test Mathlib, use a trusted checkout for the Lean release in `lean-toolchain`, with the dependencies
from its Lake manifest available in `.lake/packages`. Set
`MATHLIB_PACKAGES=DIR` for a separate directory of package sources.

```sh
make mathlib-headers MATHLIB=../mathlib4
make bootstrap-mathlib MATHLIB=../mathlib4 JOBS=8 AOT=1
```

The first command compares every source header reached from Mathlib.
The second recompiles the Mathlib.Init closure on both compilers,
compares declarations and IR, imports both products in stock Lean and
checks the root with caching off.
Set `MATHLIB_ROOTS` to a space-separated list of modules to select
a different closure. The installed Lean libraries are shared. Each
compiler reads third-party imports from its own output directory.
To extend a comparison into a new directory, include the earlier
modules in the new import closure. For example, after the commands above
run the following.

```sh
make bootstrap-mathlib MATHLIB=../mathlib4 JOBS=8 AOT=1 \
  EXTEND=_build/bootstrap-mathlib MATHLIB_OUT=_build/mathlib-int \
  MATHLIB_ROOTS=Mathlib.Data.Int.Basic
```

When a module fails but
the build finishes auditing the other branches, the manifest covers
only the verified subset. Reused modules are compared again, but the
new compiler only builds the remaining modules. Omit `EXTEND` to test
every module with the current compiler.
Full Mathlib compilation and stock import compatibility remain open.

`make kernel-fuzz CASES=2000 SEED=1` asks both kernels the same random
questions, from slean's generators in its clone: stock Lean's verdict on
each declaration must be LeanOx's, at one worker and at eight.
`make slean-kernel` compares Lean and LeanOx on twenty source fixtures
from the slean checkout in `~/src/lean/slean`. Set `SLEAN` to use a
different checkout. It needs no Rust build. The ordinary oracle suite
runs independently of that checkout.

The checker reads `LEAN_NAT_MAX_SIZE` in bytes at startup. A smaller
limit can reproduce Lean's refusal of large kernel computations.
LeanOx also keeps its own allocation budget of 8,000,000 bits.
Changing the environment variable cannot lift that budget.

When the pinned Lean version is available at build time, LeanOx records
its C compiler and linker flags for `Lean.Compiler.FFI`. The standalone
checker still builds without Lean. In that configuration those four IR
calls stay unresolved. Rebuild after replacing a toolchain in place.

Only execute trusted IR and libraries. The Unix IR runtime can load
shared libraries and look up symbols. Library constructors may run
during loading. Kernel replay never executes IR.

To compile a trusted source file, use the linked Lean compiler directly.
`-I` selects executable IR and `LEAN_PATH` supplies the complete import
path. Run from the source root so Lean can infer the module name.

```sh
opam exec --switch=5.4.0+ox -- dune build --profile release tools/ir_run.exe
lib=$(lean --print-libdir)
runner=_build/default/tools/ir_run.exe
LEAN_PATH="$lib" "$runner" -I "$lib" --fuel 4611686018427387903 \
  --compile Example.lean Example.olean
```

For command-line options and `--run`, have LeanOx build the
[shell entry](tools/Run.lean) once. To use a rebuilt compiler instead
of the installed library, set `lib=$PWD/_build/bootstrap-lean-stage2/ours`
before these commands. Set `AOT=1` on the make command to compile the
shell with the checked AOT runner.

```sh
make ir-shell IR_LIB="$lib"
LEAN_PATH="$lib" "$runner" -I _build/shell -I "$lib" --root Run \
  --init Lean --entry LeanOx.run Example.lean 'first argument' --flag
```

Several tools in the installed library define `main`. Select one
program with `--root MODULE` before `--entry`. For example, run Lake
from its IR with

```sh
_build/default/tools/ir_run.exe -j 8 -I "$(lean --print-libdir)" \
  --root LakeMain --fuel 4611686018427387903 --entry main --version
```

Repeat `--root` for additional dependencies looked up dynamically.
In this mode the linker follows imports from all roots, explicit
initializers and registered plugin modules. The first matching
`-I` directory supplies each module. An entry's owner initializes
automatically. Use `--init` to request additional initialization.
Within a directory the linker prefers `.ir` with its `.ir.sig`. A file
written without Lean's `module` header can supply embedded IR from
its `.olean`. With no roots the runner scans separate companions only.

For example, run the installed exporter and replay its output in the
installed checker, both on the LeanOx runtime.

```sh
export LEAN_SYSROOT=$(lean --print-prefix)
runner=_build/default/tools/ir_run.exe
"$runner" -I "$LEAN_SYSROOT/lib/lean" --root LeanExport --entry main Init.Prelude -- Nat.add > _build/add.ndjson
"$runner" -I "$LEAN_SYSROOT/lib/lean" --root LeanChecker --entry main --from-export _build/add.ndjson
```

The compiled frontend follows the same roots. Use `--root LeanIR`
for postponed code generation. Only linked selections are installed.

`--entry NAME` calls a trusted Lean main function. A successful `IO Unit`
returns exit status zero and `IO UInt32` supplies the exit status.
It forwards every subsequent argument literally and returns the program's
exit status without the usual timing summary. The runner trusts the
entry signature. `LeanOx.run` uses Lean's own shell to elaborate the file
and run its `main`. Add project imports to `LEAN_PATH` as needed.
Programs using unresolved runtime externs still fail.

For an experimental faster frontend, run `make ir-frontend` and use
`_build/ir_frontend.exe` in place of `_build/default/tools/ir_run.exe`
above. It compiles [246 frequently used functions](tools/aot/frontend.txt)
to OxCaml and interprets the rest. See [measurements](FASTER.md).
The runner checks the selected bodies and their callees' interfaces
before initialization. Compiled functions share the interpreter's
step budget. Rebuild after changing the Lean library. Use trusted
inputs only. Kernel replay is unchanged.

Use `LeanOx.shell` for frontend options on either side of the file. For example,
with the same runner, imports and environment, replace the last line with

```sh
  --init Lean --entry LeanOx.shell -Dpp.universes=true --run Example.lean --flag
```

Without `--run`, the shell checks the file. To see cumulative frontend
timings, pass `--profile` before the file. Add `-Dprofiler.threshold=0`
for individual timings down to the smallest actions. Nested actions
report their own time and different workers may overlap. Native Lean's
startup and interpreter timings are specific to that runtime.

Use `-o Example.olean` to
write an importable module or `--deps-json` to inspect its header.
Options end at `--` or `--run` (`-r`). Short options can
be grouped. For example, `-qDpp.universes=true` sets quiet mode and
passes the rest of the token to `-D`. Use `--features` to print the
features reported by the pinned Lean shell. The supported flags and
parameters are listed in [Run.lean](tools/Run.lean). Lean's help
describes the full upstream CLI. This entry rejects unsupported flags,
including process limits. Set interpreter parallelism before `--entry`.

For a plugin built from Lean, supply the compiled modules with `-I`
and pair each initializer with its module. For example, a host function
`runHost` that calls `Lean.loadPlugin` on `libExample.so` can run with

```sh
_build/default/tools/ir_run.exe -I build -I "$(lean --print-libdir)" \
  --plugin-ir build/libExample.so initialize_Example Example runHost
```

To load the same plugin before elaborating a source file, give the
binding to the runner and the plugin option to Lean's shell.

```sh
LEAN_PATH="build:$lib" _build/default/tools/ir_run.exe -I _build/shell -I build -I "$lib" \
  --plugin-ir build/libExample.so initialize_Example Example \
  --init Lean --entry LeanOx.shell --plugin=build/libExample.so ExampleUse.lean
```

Use `--plugin=PATH=SYMBOL` or `-p PATH=SYMBOL` for an explicit initializer.
`--load-dynlib=PATH` loads the library without calling the Lean initializer.

The native symbol must exist. LeanOx runs the corresponding module's
IR initializer in the same program as the host, so both see the same
Lean references. Supply the library, `.ir` and `.olean` from the same
build. The pairing is trusted and LeanOx cannot check that the native
code corresponds to the module. Repeat the option for nested plugins.
Native-only initializers and arbitrary native externs remain unsupported.
The [plugin test](test/ir_plugin.py) builds both artifacts and compares
initialization with stock Lean.

The IR runtime uses the toolchain's `libuv.a` for CPU, memory, network
interfaces and process titles on Unix. If the archive lacks
`uv_get_available_memory` or is absent, these eight calls stay unresolved. Set `LEANOX_UV=off` at
build time to omit the binding.

The IR runtime uses the pinned toolchain's static CaDiCaL 2.1.2 library
for incremental SAT solving. The checker builds without it. Set
`LEANOX_CADICAL=off` at build time to omit the binding. To run
`bv_decide` in the IR frontend, put `$(lean --print-prefix)/bin` on
`PATH` so the tactic can obtain an LRAT proof from the matching executable.

## Try it

```sh
L=_build/default/bin/main.exe
"$L" native examples/Native.lean
"$L" eval --native examples/Native.lean sumSquares 7 24
"$L" native --no-axioms --oracle proofs/Batches.lean
"$L" export -j 4 --oracle examples/Inductive.lean > _build/inductive.ndjson
"$L" check --no-axioms _build/inductive.ndjson
"$L" check -j 4 test/data/demo.ndjson
make prove-kernel JOBS=8
"$L" eval --native examples/Demo.lean factorial 25
"$L" eval --native examples/Equations.lean fib 100
```

The evaluations return `625`, `15511210043330985984000000` and `354224848179261915075` respectively. Evaluation type-checks all supplied declarations and the requested application, then prints its weak head normal form. Arguments are natural numbers. This is kernel computation, with no IO or executable code generation.

| Command | What runs |
| --- | --- |
| `native FILE.lean` | OxCaml lexer, parser, elaborator and kernel with a 1,195-declaration axiom-free core and extra imports for loops and ranges |
| `build -o DIR FILE.lean` | Native source checking and parallel generation of Lean 4.37.0 binary modules, including public and private parts for `module` sources |
| `build --ir DECL` | Include interpreter code for a local definition and its executable dependencies. Repeat for multiple entry points |
| `serve FILE.lean` | Resident native project with incremental elaboration and kernel checks over JSON lines |
| `export FILE.lean` | Native elaboration and checking, then Lean-compatible NDJSON on stdout |
| `check FILE.olean [DECL ...]` | Read compiled modules and check selected declarations and their dependencies. A module name such as `Mathlib` in place of the file is looked up in `-I`, `LEAN_PATH` and `LEAN_SYSROOT` |
| `export FILE.olean [DECL ...]` | Check the same selection and emit Lean-compatible NDJSON |
| `-I DIR` | Additional search directory for binary imports. May be repeated |
| `check FILE.ndjson` | OxCaml reader and kernel, with no Lean process. Use `-` for stdin. With `--oracle` both checkers read one temporary copy |
| `verify FILE.lean [DECL ...]` | Reference Lean frontend, followed by OxCaml checking of the exported dependency closure |
| `eval FILE DECL [NAT ...]` | Check, then reduce. Use `--native` for the native source path |
| `compile -o OUTPUT FILE DECL ...` | Check, lower and compile named functions from native source with `--native`, reference source, a binary module or an export |
| `--emit-ml` | Write generated OxCaml source at the specified output path |
| `--verified-module THEOREM` | Require a theorem and generate a native .ml/.mli pair |
| `--int-bound THEOREM` | Use an input bound to expose a Nat function on machine integers |
| `--allow-axiom NAME` | Trust this named assumption in a verified module |
| `--emit-module` | Write an OxCaml module with typed bindings for the selected Lean definitions |
| `--oracle` | Replay terms with Lean. For `build`, replay the generated modules directly. On native source, also check the original project with Lean |
| `-R DIR` | Root of local native source modules. Defaults to the directory containing the entry file |
| `--no-axioms` | Fail if the checked environment contains any axiom, even one unused by the final declaration |
| `-j N` | Maximum domain count, including the calling domain. Defaults to the CPU recommendation. Use `-j 1` for sequential execution |
| `--fuel N` | Per-declaration work limit, 500000 by default. Exhaustion fails the run and is inconclusive about validity |

For a small export with string literals, Lean 4.36’s `leanchecker --from-export` can visit a proof before loading `String.ofList` and `Char.ofNat`. We reproduced this with `Tagged.other` from [MatchPatterns](proofs/MatchPatterns.lean) under reduced imports. Run `lean --run bridge/ReplayExport.lean FILE.ndjson` to check that diagnosis. It sends the unchanged declarations to the standard Lean kernel in two groups, starting with those literal dependencies. The ordinary `--oracle` check continues to report failures directly.

### Compiled Lean modules

Leanox can read Lean 4.37.0 modules directly. `check` also reads those of Lean 4.38.0-rc1. Locate the installed library once, then check, evaluate or compile functions with no Lean process. For independent verification, add `--oracle` to replay the resulting export in standard Lean.

```sh
L=_build/default/bin/main.exe
LIB="$(lean --print-prefix)/lib/lean"
"$L" check -j 8 --oracle "$LIB/Lean.olean"
"$L" eval --no-axioms "$LIB/Init.olean" Nat.gcd 504 156
"$L" compile --no-axioms -j 8 -o _build/gcd "$LIB/Init.olean" Nat.gcd
_build/gcd 504 156
"$L" native --no-axioms --oracle --prelude "$LIB/Init.olean" --prelude-root Nat.gcd examples/Binary.lean
```

Both GCD calls return `12`. The [source example](examples/Binary.lean) uses the same 262 imported declarations. Repeat `--prelude-root` to select more names. Without explicit roots, `check`, `export` and `--prelude` follow the default `leanexport` selection across the entire import graph. `eval` and `compile` select the named functions and their dependencies. Counts and `--no-axioms` apply to the selected closure.

To check a Lake project as `leanchecker` does, name the module and let Lake supply the search path:

```sh
make install PREFIX="$HOME/.local"
cd ~/src/mathlib4
lake env leanox check -j 8 Mathlib
```

`check` and `export` take a module name wherever they take a file. A run prints the number of declarations checked, the errors and the axioms used, and exits with an error if any declaration fails. See [checking Mathlib](BENCHMARKS.md#checking-mathlib) for timings beside slean and `leanchecker`.

The first check of a closure of `.olean` files decodes every module. After its verdict it leaves a low-priority process behind that writes the result to a cache file, and later checks of the same files map that and start checking at once (Mathlib loads in about 1 s, not 5). `leanox cache FILE` writes the cache and waits, for a CI job or a container, where nothing outlives the command. The process writes what it did to `write.log` in the cache directory. The cache is in `$LEANOX_CACHE`, else `$XDG_CACHE_HOME/leanox`, `~/Library/Caches/leanox` or `~/.cache/leanox`. It belongs to the exact files and LeanOx executable that wrote it. After an edit, the modules that changed and those that import them are decoded again and the rest is taken from the cache; when more than an eighth of the files changed, it is rebuilt. It is trusted as the `.olean` files are. Set `LEANOX_CACHE=off` to do without it. `-j N` sets the workers that check, `LEANOX_LOAD_JOBS` those that load, and `LEANOX_STATS=1` prints the time and CPU of each loading phase and the kernel's counters.

`leanox check --trust-dependencies MODULE` checks only the library that `MODULE` is in: every module of its closure under the same search directory. Everything else is trusted without being checked, and the output lists it by directory, with counts of modules and declarations. For a small project on Mathlib with a valid cache that is 0.9 s, or 1.2 s after an edit, against 15 s for the full check. The result is only as good as an earlier full check of those same dependencies, which LeanOx does not look for. The axiom count and `--no-axioms` still cover the whole closure. The full check is the default.

Keep any `.olean.server` and `.olean.private` files beside the corresponding `.olean`. Leanox searches `-I` directories in order, `LEAN_PATH`, the library under `LEAN_SYSROOT`, the entry directory and the nearest ancestor containing `Init.olean`. For a custom binary outside the toolchain, pass `-I "$LIB"` along with its package roots. The decoder targets the pinned 64-bit little-endian format. It uses the full private view for kernel checking. Native elaboration also reads exported aliases, protected names, pattern tags, classes, ordered structure fields and parents, class output positions, global instance priorities and instance synthesis order. Compilation uses imported inline attributes. The interpreter backend also reads imported calling conventions. It skips imported executable bodies. See [binary import](ARCHITECTURE.md#binary-import) for details.

### Local source projects

[Main.lean](examples/Modules/Main.lean) imports two modules that share a structure and a class defined in [Series.Base](examples/Modules/Series/Base.lean). Try checking, evaluating and compiling the project.

```sh
L=_build/default/bin/main.exe
"$L" native --no-axioms --oracle examples/Modules/Main.lean
"$L" eval --native -j 8 examples/Modules/Main.lean combined 5
"$L" compile --native -R examples/Modules -o _build/series examples/Modules/Main.lean combined
_build/series 10
```

The last two results are `50` and `175`. The native loader resolves `import A.B` to `A/B.lean` under the source root first. If absent, it looks for `A/B.olean` in `-I` directories, the source root, `LEAN_PATH` and the nearest ancestor of the source root containing `Init.olean`. It rejects source cycles, duplicate definitions, references to unimported siblings and binary dependencies that depend on a local source module in the same build. With `--oracle`, Lean compiles the local dependencies in a temporary directory before checking the entry file and replaying the native export.

### Writing modules for standard Lean

Build the same project with Leanox and import its four generated modules through `Main`. The output directory goes on the client's `LEAN_PATH`.

```sh
L=_build/default/bin/main.exe
"$L" build -j 8 --no-axioms --oracle --ir combined -o _build/leanox-lib examples/Modules/Main.lean
cat > _build/UseSeries.lean <<'EOF'
import Main
open Series
#synth Weight Sample
#eval combined 5
example : combined 5 = 50 := rfl
example : score ({ index := 7, value := 4 } : Sample) = 11 := rfl
EOF
LEAN_PATH=_build/leanox-lib lean _build/UseSeries.lean
"$L" eval -I "$(lean --print-prefix)/lib/lean" _build/leanox-lib/Main.olean combined 5
```

Both Lean’s `#eval` and Leanox’s kernel evaluation return `50`. The `--ir combined` option includes code for the functions that `combined` uses across all four modules. Without `--ir`, the files support proofs and kernel reduction. Downstream definitions can then require `noncomputable def`.

The native writer uses `-R` for module names and `-I` for binary dependencies. It checks the project, stages the files and reads the declarations back before replacing individual outputs. Use a dedicated output directory. Existing files with matching paths can be replaced. The writer rejects incomplete sets of companion files. Removal of stale outputs and atomic replacement of a whole project are outside this command.

Without `--oracle` this works independently of Lean. For source-only projects Leanox checks against its bundled subset of `Init`, while normal generated modules import the installed `Init`. This can miss name conflicts with the full library. Replacement preludes are unavailable for `build`. **Use `--oracle` before relying on these experimental files.** It checks the original sources with Lean, recomputes cached data and replays each generated module against its imports before publication. It also runs Lean's IR checker on generated functions. Passing those checks does not establish execution equivalence. Use trusted inputs only. Lean trusts the contents of imported binary modules.

Lean resolves an entire package from one search root. If you rebuild part of an installed package like `Init`, put its new files and the remaining dependencies under one root for downstream clients. The oracle stages those dependencies temporarily for its own checks.

The writer targets the pinned 64-bit Lean build. It includes namespaces, basic record and projection metadata, class output metadata, named and anonymous global instances with their synthesis order, abbreviation reducibility, inline attributes, pattern tags and auxiliary recursors. Some generated or nested binders lack source names. Instance indexing is partial. General attributes remain unsupported.

The [interpreter backend](ARCHITECTURE.md#lean-interpreter-code) supports a pure subset with boxed calling conventions. Examples include natural arithmetic, strings, closures, list and array operations, products, simple records, enumerations, vectors indexed by naturals and tree recursion. It rejects unsupported dependencies it detects. Packed scalar fields, erased fields, general indexed and nested data, IO, arbitrary imported calling conventions and linking to native Lean binaries are outside its scope. Use `compile` for standalone OxCaml executables.

### Lean 4.36 module visibility

[Inspect.lean](examples/Visibility/Inspect.lean) imports private definitions from `Numbers` with `import all` and re-exports `Library` with `public import`. A downstream Lean module can reduce the exposed definition `Inspect.plusOne` and execute `Library.total` even though the latter's body is hidden.

```sh
L=_build/default/bin/main.exe
"$L" build -j 8 --no-axioms --oracle --ir Inspect.plusOne --ir Library.total --ir Numbers.answer -o _build/visible examples/Visibility/Inspect.lean
cat > _build/UseVisibility.lean <<'EOF'
module
public import Inspect
public meta import Inspect
example : Inspect.plusOne 6 = 13 := rfl
#eval Library.total 9
#print axioms Library.sample
EOF
LEAN_PATH=_build/visible lean _build/UseVisibility.lean
```

Lean prints `21` and reports that `Library.sample` uses no axioms. The ordinary import makes the types available and the meta import supplies executable code to the interpreter.

Without a `module` header, declarations default to public. A `private` declaration gets a file-specific name, so different files can use the same private helper name. Clients can still use public results that rely on those helpers.

With a `module` header, declarations default to private. Use `public` on a declaration or `public section` to publish signatures. Use `@[expose]` on a definition or section to publish definition bodies. The native frontend also exposes `abbrev` and data instance bodies by default. A plain import sees the imported module's public declarations and public imports. The kernel checks the complete definitions, including the bodies hidden from clients. Leanox supports a subset of these rules and does not enforce all meta phase restrictions.

For a source with `module`, the writer generates `.olean`, `.olean.server`, `.olean.private`, `.ir` and `.ir.sig`. Server data currently omit source positions. Choose executable roots with `--ir`. Other definitions without generated code in these modules are marked noncomputable so clients can still use them in proofs.

### Mixing source and compiled imports

The [mixed example](examples/Mixed/App/Main.lean) imports a local client and a compiled module. Both use a [shared library](examples/Mixed/Library/Shapes.lean) defining a record, a class and an instance. Build the two library modules with Lean, compile the application with Leanox, check it with both kernels and run it with

```sh
make mixed JOBS=8
```

The program outputs `8`. After building the library, you can evaluate the same application directly in Leanox.

```sh
_build/default/bin/main.exe eval --native -I _build/mixed-lib \
  -I "$(lean --print-prefix)/lib/lean" examples/Mixed/App/Main.lean result 5
```

Each source file starts with an implicit prelude unless it begins with `prelude`. The example explicitly imports only `Init.Prelude` at the bottom of the dependency graph. Normal mixed projects load the full `Init.olean` by default, so pass `-I "$(lean --print-prefix)/lib/lean"` or include that directory in `LEAN_PATH`. One-shot commands check all selected declarations, including the standard library's axioms. `--prelude FILE.olean` can replace the implicit prelude. `--prelude-root` limits that replacement and leaves ordinary imports intact. NDJSON preludes are supported for source-only projects.

For source-only projects the default remains the small embedded prelude. Explicit `import Init` selects the configured prelude, using the full binary if available on the search path and no replacement was specified. There is no Lake package resolution.

### Incremental builds

Run `serve` from an editor or a shell. Each request rereads the sources and checks the paths and bytes of all imported binary parts. Binary changes invalidate the snapshot. The file and parsing counters count local source files. You can edit those files between requests. The server replies with one JSON object per line and exits on EOF.

```sh
L=_build/default/bin/main.exe
printf '%s\n' '{"op":"check"}' '{"op":"eval","name":"combined","args":[5]}' |
  "$L" serve -j 8 --no-axioms examples/Modules/Main.lean
```

On the first request the server checks the four files and 1,227 declarations. With unchanged inputs the second response reports `"value":"50"` and zero for `parsed`, `elaborated` and `checked`. These counters measure files parsed, commands elaborated and declarations checked on this request. Local `variable` commands count toward elaboration. The kernel counts all declarations, including the prelude, on a fresh build.

| Request | Effect |
| --- | --- |
| `{"op":"check"}` | Rebuild the current source and return counts and elapsed seconds |
| `{"op":"eval","name":"combined","args":[5]}` | Rebuild, then evaluate a declaration. Natural arguments can also be decimal strings |
| `{"op":"export"}` | Rebuild and return the complete export in the `ndjson` string |
| `{"op":"reset"}` | Drop the in-memory snapshot so the next request starts fresh |

A failed build returns `"ok":false` and an error message. The previous successful snapshot stays available for reuse once the source is fixed. The server never substitutes an old result for an invalid edit. `--oracle` runs the reference source check and export replay on every successful native check, including cache hits. Use only trusted sources with this option. The cache lives for one process and covers one project. Files are read separately, so finish saving a multi-file edit before requesting a check. See [incremental builds](ARCHITECTURE.md#incremental-builds) for the trust assumptions.

### Verified OCaml libraries

See [Verified modules for LeanOx and slean](VERIFIED-MODULES.md) for the
Rust implementation guide, shared proof requirements and parity tests.

Run `make verified-modules` to build and test two libraries of Lean
definitions with OxCaml clients. The [policy example](examples/verified_access)
needs only the built-in prelude to generate its code. The Make target also
checks the sources with stock Lean and runs the parallel scheduler below.
It tests that a broken proof, an unrelated theorem or an undeclared
assumption stops generation and leaves both previous files unchanged.

The [Vermod design](vermod/DESIGN.md) and [requests](vermod/requests)
are pinned in [vermod.lock](vermod.lock). The [Dune rules](examples/verified_access/dune)
use the [LeanOx adapter](tools/vermod_leanox.py) to pass the shared
proof requirements and exports to the compiler. For example, see the
[quota request](vermod/requests/Quota.json) and [its source](examples/verified_access/Quota.lean).

The generated files belong to the `policies` library. Its [client](examples/verified_access/client.ml)
imports the modules directly. Neither module starts Lean at runtime.

```ocaml
open Policies
open Access

let request = {lean_role=Editor; lean_locked=false}
let decision = lean_review request (Z.of_int 17)
let ticket = lean_approvedTicket request (Some (Z.of_int 17))
let approved = Quota.lean_grant 12 8
```

The public result type is `Denied | Granted of lean_request * Z.t`.
Lean `Option Nat` becomes `Z.t option` in both directions.
For every ticket, the proofs require `review` to deny readers and locked
editors and to grant unlocked editors the original request and ticket.
The optional interface returns `None` on denial and preserves the supplied
option on approval, including `None`.
The same module exports a recursive rule tree. A leaf checks the
request's edit permission. A branch requires both subtrees to pass.
Lean proves these equations for arbitrary requests and subtrees.

```ocaml
let rule = Both (Single request, Single request)
let reader = {request with lean_role=Reader}
let restricted = lean_requireEditor rule reader
let () = assert (lean_permits rule && not (lean_permits restricted))
```

The quota function has type `int -> int -> int`. Edit either Lean
source and Dune checks its proofs before rebuilding the client.

- Repeat `--verified-module THEOREM` to require named proofs. Every
  export must occur in a required statement, directly or through a
  definition. A reference confined to the proof body does not count.
  This catches stale or missing connections. Review the
  statements themselves to decide whether they specify enough.
- By default the proof and export dependencies must be free of axioms.
  `--allow-axiom NAME` explicitly trusts a declaration by name in the
  chosen inputs. Review its type and source. `--no-axioms` rejects
  axioms anywhere in the checked environment.
- `--int-bound THEOREM` requires a theorem of the form
  `∀ x y : Nat, Nat.le (f x y) y`. Any arity and any one of the
  arguments as bound work. All arguments must occur in order, with
  no additional assumptions. [Quota.lean](examples/verified_access/Quota.lean)
  proves the grant never exceeds the limit. Negative OCaml integers
  are rejected, intermediate arithmetic retains Lean's Nat semantics
  and the conversion back to `int` is checked.
- Plain structures and inductives become OCaml records and variants.
  Type parameters become OCaml type variables. Recursive constructors
  can refer to their own type or a sibling in a mutual declaration
  with the same parameters in order. Pass finite, acyclic values.
  Conversion uses stack proportional to tree depth and visits shared
  subtrees once per occurrence. Indexed families, value parameters,
  higher-kinded parameters and inherited records need a wrapper.

[Generic.lean](test/data/Generic.lean) uses one binary tree at two
element types. Some exports have concrete signatures.
The [OCaml client](test/generic_test.ml) uses these declarations

```ocaml
type 'a0 lean_tree = Leaf of 'a0 | Fork of 'a0 lean_tree * 'a0 lean_tree
type ('a0, 'a1) lean_tagged = { lean_value : 'a0; lean_tag : 'a1 }
val lean_combine : Z.t lean_tree -> Z.t lean_tree -> Z.t lean_tree
val lean_annotate : bool lean_tree -> Z.t -> (bool lean_tree, Z.t) lean_tagged
val lean_swap : (bool lean_tree, Z.t) lean_tagged -> (Z.t, bool lean_tree) lean_tagged
```

The required proofs specify the tree constructor, the two record fields,
and how swapping the fields changes their order. Closed conversions
are built once and shared across calls and domains.

The same module also exports functions quantified over data types.
Lean's type arguments become OCaml type variables. For example, the
theorem `exchange_eq` proves that `exchange x y` returns `(y, x)`.
The conversion preserves the identity of opaque OCaml payloads.

```ocaml
(* lean_exchange : 'a -> 'b -> 'b * 'a *)
let cell = ref 3
let f, same_cell = lean_exchange cell (fun x -> x + 1)
let () = assert (f 41 = 42 && same_cell == cell)
```

A function with only type arguments takes `unit` in OCaml, as in
`lean_absent () : string option`. When a parameter has a function
type, Lean can call it. The same conversion also lets OCaml call a
closure returned inside a Lean value.

```ocaml
open Generic

let digits = Option.get (lean_compose String.length string_of_int)
let () = assert (digits 42 = 2)
let () = assert (lean_foldPair ( ^ ) "a" "b" "c" = "abc")
```

`foldPair_eq` proves that the result is `step (step init x) y`.
The proof assumes a total, deterministic, pure function. LeanOx
doesn't verify the OCaml callback. Exceptions propagate to the caller,
and concrete results must satisfy the usual conversions, including
nonnegative `Nat`. Avoid relying on the order or number of side effects.

Dependent callbacks, quantified propositions and higher-kinded
parameters are unsupported. The standalone JSON driver needs concrete
entries without callbacks.

[Inductive.lean](examples/Inductive.lean) defines even and odd step
counts together. Both have a constructor called `more`. LeanOx prefixes
each constructor in a mutual group with its type name. The
[client test](test/steps_test.ml) uses the generated interface

```ocaml
type lean_evenSteps = EvenSteps_zero | EvenSteps_more of lean_oddSteps
and lean_oddSteps = OddSteps_more of lean_evenSteps
val lean_evenStep : lean_oddSteps -> lean_evenSteps
val lean_oddStep : lean_evenSteps -> lean_oddSteps
val lean_evenLength : lean_evenSteps -> Z.t
```

The required theorem `twoSteps` proves that taking an odd step followed
by an even step increases the measured length by two for every even
starting value.

The proof applies to the Lean definitions. The translation, runtime,
data conversions and OCaml client remain trusted. Use Dune to manage
both outputs together. A failed proof writes neither output.

### Call a proved partition rule from OxCaml

Run `make verified-scheduler` with the pinned Lean toolchain installed.
The [demo](examples/verified_scheduler/demo.ml) sums the integers 1 to 10
on three workers and prints `10 26 19 => 55`.

Keep the rule and the proof together in [Scheduler.lean](proofs/Scheduler.lean).
For a positive chunk size, `covered`, `owner` and `disjoint` show that
every valid index belongs to exactly one range and every index in a
range is valid. The [Dune rules](examples/verified_scheduler/dune)
check that file with LeanOx and stock Lean, then use `--verified-module`
to generate `plan.ml` and `plan.mli` in the build directory. The OCaml caller sees
two ordinary functions.

```ocaml
val lean_chunks : Z.t -> Z.t -> Z.t
val lean_bounds : Z.t -> Z.t -> Z.t -> Z.t * Z.t
```

For example, the last chunk starts at 8 and stops just before 10.

```ocaml
let first, stop = Plan.lean_bounds (Z.of_int 10) (Z.of_int 4) (Z.of_int 2)
```

The host checks the positive chunk size and dispatches the work. The
proof covers the range arithmetic. The compiler, runtime, worker
execution and sum remain trusted. The module links directly with Zarith
and needs no Lean process at runtime.

For a cross-check, `make bootstrap-elab` compiles that same file with
both frontends. A [Lean client](test/data/front/Scheduler.use.lean)
imports each result and proves that the demo's plan is
`[(0, 4), (4, 8), (8, 10)]`. It also uses the imported theorems to
prove that each valid index has a unique owner and lists the axioms
the proofs depend on.
This longer test is optional for running the demo.

To use your own definitions, export monomorphic functions with distinct
final names made of ASCII letters, digits, underscores or apostrophes.
`A.f` becomes `lean_f`. The interface maps `Nat` to nonnegative `Z.t`,
`Bool` to `bool`, `String` to UTF-8 `string` and `Char` to `Uchar.t`.
Pairs, options, lists and arrays can nest. Arrays are copied across the
boundary. For records and variants, see [Verified OCaml libraries](#verified-ocaml-libraries).
Nondependent Lean function arguments become curried OCaml functions.

### Compile and run

Compile a program using only Leanox and the OxCaml toolchain. Local Dune builds record the compiler and library paths. Rebuild after moving the switch. A build with `LEANOX_PORTABLE=1` uses the active `OPAM_SWITCH_PREFIX` for compilation and looks for Zarith and Yojson in absolute `OCAMLPATH` directories and the switch library directory.

```sh
L=_build/default/bin/main.exe
"$L" compile --native --no-axioms -j 8 -o _build/math examples/Equations.lean fib sumDown zipSum
_build/math fib 100
_build/math zipSum '[1,2,3]' '[4,5]'
printf '%s\n' '["fib",10]' '["sumDown",1000,0]' | _build/math --batch -j 4
```

These calls return `354224848179261915075`, `[5,7]`, `55` and `500500`. Arguments and results use JSON. With one entry point, pass just its arguments. With several, put the name first. Batch input is always one JSON array per line beginning with the name. Each batch contains up to 4,096 calls. The program writes results in input order.

The [names example](examples/Names.lean) accepts a `Lean.Name` as a JSON array of components from root to leaf. The empty array is the anonymous name. A component such as `"2"` is a string and `2` is a numeric index. A `Char` argument must be a string containing one Unicode scalar. These calls return `2`, `1` and `["A","B","a.b",42]`.

```sh
"$L" compile --native --oracle --no-axioms -j 8 -o _build/names examples/Names.lean Names.classify Names.describe Names.build
_build/names Names.classify '["Nat","add"]'
_build/names Names.describe '"cat"' '"猫"'
_build/names Names.build '"a.b"' 42
```

The [array example](examples/Arrays.lean) uses the bundled prelude. Lists and arrays both use JSON arrays. These calls return `[2,3,4]`, `[3]` and `99`.

```sh
"$L" compile --native --no-axioms --oracle -j 8 -o _build/collection examples/Arrays.lean Arrays.grow Arrays.window Arrays.lookup
_build/collection Arrays.grow '[1,2,3]'
_build/collection Arrays.window '[1,2,3,4,5]' 1 4
_build/collection Arrays.lookup '[]' 0
```

For parallel work within a single call, generate a larger prelude with the pinned Lean. It includes `Array.map` and `Array.range` and depends on `propext`.

```sh
make array-prelude JOBS=8
"$L" compile --native --oracle --prelude _build/arrays.ndjson -j 8 -o _build/arrays examples/ParallelArrays.lean ParallelArrays.checksum ParallelArrays.stable
_build/arrays -j 8 ParallelArrays.checksum 65536 256
_build/arrays -j 8 ParallelArrays.stable 12
```

The [checksum](examples/ParallelArrays.lean) returns `70364160082904`. Large independent maps and filters can share work across domains. The runtime joins chunks in input order, so the second example returns `[10,7,4,1]` after reversing the filtered array. Folds and short-circuiting predicates run in order. See [benchmarks](BENCHMARKS.md#parallel-array-traversal) for timings.

The [display example](examples/Display.lean) derives a printer and a hash function for a recursive tree and a record. Compile the functions, then print the same tree with two line widths.

```sh
"$L" compile --native --no-axioms -j 8 -o _build/display examples/Display.lean Display.treeHash Display.showReport
_build/display Display.treeHash 5
_build/display Display.showReport 5 30
_build/display Display.showReport 5 200
```

The hash is `15140400048558223741`. The first report breaks over several lines and the second fits on one. The executable returns both reports as JSON strings.

The bundled prelude includes list operations, arithmetic classes and string literals. The [classes example](examples/Classes.lean) uses a polymorphic class with instances for natural numbers and lists.

```sh
"$L" compile --native --no-axioms -o _build/classes examples/Classes.lean timesThree weighted
_build/classes timesThree '[1,2,3]'
_build/classes weighted 7 6
```

These return `[3,6,9]` and `43`. The following batch exercises [dependent instance search](examples/Outputs.lean), retrying an alternative output and calling polymorphic methods. It prints `7`, `9` and `[3,5]` in order.

```sh
"$L" compile --native --oracle --no-axioms -j 8 -o _build/outputs examples/Outputs.lean Outputs.run Choices.backtrack Methods.run
_build/outputs --batch -j 4 <<'JSON'
["Outputs.run",[true,false,true]]
["Choices.backtrack",8]
["Methods.run",[3,5]]
JSON
```

[Boolean equality](examples/BooleanEquality.lean) lets the same tree comparison use natural equality or a custom parity test. These calls return `false`, `true` and `false`.

```sh
"$L" compile --native --oracle --no-axioms -o _build/equality examples/BooleanEquality.lean Compare.same Compare.parity Compare.color
_build/equality Compare.same 4 6
_build/equality Compare.parity 4 6
_build/equality Compare.color '"Compare.Color.red"' '"Compare.Color.blue"'
```

For the larger [library example](examples/Library.lean), generate a replacement prelude once with the pinned Lean's `leanexport`. Its dependencies include three axioms. The following compile command then parses, elaborates, checks and compiles the source in OxCaml. Add `--oracle` for a separate check by standard Lean.

```sh
make library-prelude
"$L" compile --native --prelude _build/library.ndjson -o _build/library examples/Library.lean sortInput stringInput
_build/library sortInput '[9,2,4,2]'
_build/library stringInput '"Lé🙂"'
```

The supported entry arguments are monomorphic naturals, booleans, strings, Unicode characters, Lean names, lists, arrays, pairs and non-indexed enumerations. Pass a nullary constructor by its fully qualified name or as an object such as `{"ctor":"Compare.Color.red","fields":[]}`. Functions may use higher-order and user-defined data internally. Other output constructors are JSON objects with `ctor` and `fields` keys. Proofs and types are erased. An executable dependency on an axiom fails compilation. The backend covers a pure subset. IO, foreign implementations, Lean's runtime ABI and general code generation remain unfinished. Recursive data and large natural-number computations can exhaust stack or memory. The kernel fuel setting does not bound execution of compiled programs. The oracle checks the terms before code generation. It provides no guarantee that the generated machine code preserves their meaning.

### Native source coverage

The native frontend accepts `def`, `noncomputable def`, `theorem`, `opaque`, `axiom`, `structure`, `class`, named or anonymous `instance` and `inductive` declarations, including `mutual` blocks of inductives. The `where` before constructors is optional. An inductive with no constructors is empty, while a structure with no fields has a single constructor. Supply a replacement prelude with `--prelude FILE.ndjson` or `--prelude FILE.olean`. The lexer separates logical operators and angle brackets even when they touch identifiers. With the corresponding types imported, `×` and `×'` bind more tightly than `⊕` and `⊕'`. All four operators associate to the right.

| Example | Native features |
| --- | --- |
| [Operators](examples/Operators.lean) | Mapping, binding, sequencing, lazy alternatives, shifts and structures callable through `CoeFun` |
| [Names](examples/Names.lean) | Name quotations, `decl_name%`, character and string patterns, forward and reverse pipelines |
| [Arrays](examples/Arrays.lean) | Array literals and patterns, dependent indexing, a custom `GetElem` instance, bounded folds, slicing and persistent updates |
| [ParallelArrays](examples/ParallelArrays.lean) | Nested maps, stable filtering and short-circuiting predicates with the optional array prelude |
| [Display](examples/Display.lean) | Recursive `Repr` and `Hashable` instances, Unicode record fields, grouping, alignment and indentation |
| [Simplify](examples/Simplify/Main.lean) | Imported simplification rules, an exposed definition and a proof using only a named rule |
| [Mixed](examples/Mixed/App/Main.lean) | Compiled libraries, record fields, imported class instances and import order |
| [Modules](examples/Modules/Main.lean) | Local source imports, nested namespaces, plain `open` and a class instance shared across files |
| [Sections](examples/Sections.lean) | Scoped universes, typed section variables, local instances and `include` and `omit` for named proof hypotheses |
| [Native](examples/Native.lean) | Universes, dependent functions, lambdas, applications, typed and inferred lets, Nat arithmetic and equality |
| [Arguments](examples/Arguments.lean) | Named calls, dependent defaults, partial applications and recursive calls with reordered arguments |
| [Inline](examples/Inline.lean) | Higher-order specialization, lazy arguments, partial applications and runtime diagnostics |
| [Defaults](examples/Defaults.lean) | Dependent field defaults, record updates, empty collections and combined `deriving Inhabited, DecidableEq` |
| [Derived](examples/Derived.lean) | Checked `deriving DecidableEq` for an enumeration, a record and a recursive polymorphic tree |
| [Universes](examples/Universes.lean) | Inference of result universes from constructor fields, including propositions and recursive types |
| [Inductive](examples/Inductive.lean) | Indexed, higher-order, mutual and nested inductives with explicit recursors |
| [Helpers](examples/Helpers.lean) | `where` and `let rec`, nested helpers, forward references, implicit parameters, captured instances and list accumulators |
| [Patterns](examples/Patterns.lean) | Pattern lambdas, named patterns, trailing `..`, grouped alternatives and placeholder functions |
| [Equations](examples/Equations.lean) | Equation clauses, `match`, nested patterns, list literals, structural recursion, accumulators, indexed families and Fibonacci |
| [Implicit](examples/Implicit.lean) | Leading implicit arguments, universe inference, products, method calls and equality rewriting |
| [Shared](examples/Shared.lean) | Tuples, numeric projections, shared lists, partial constructors, closures and large natural numbers |
| [Anonymous](examples/Anonymous.lean) | Generated instance names, method equations, indexed classes, `OfNat`, `nomatch` and composition |
| [BooleanEquality](examples/BooleanEquality.lean) | Derived Boolean equality and proofs for trees and enumerations, plus a custom comparator |
| [Loops](examples/Loops.lean) | Mutable state, nested loops, custom iterators and early exits |
| [Actions](examples/Actions.lean) | Sequencing, early returns, patterns, custom monad operations and instance selection |
| [Outputs](examples/Outputs.lean) | Inferring class outputs and universe levels, retrying instances, and methods polymorphic in their arguments |
| [Classes](examples/Classes.lean) | Structures, projections, instance search, generic arithmetic, mapping, folding, escaped strings and non-leading implicits |
| [Library](examples/Library.lean) | List sorting, Unicode length, append, division and GCD with the optional library prelude |
| [Demo](examples/Demo.lean) | The same source works with `native` and `verify`, including `rw [Nat.two_mul]`, factorial and `p.swap.swap` |
| [Conditions](examples/Conditions.lean) | Comparisons, `decide`, Boolean operators and `if` with or without a named proof |
| [MatchPatterns](proofs/MatchPatterns.lean) | Tagged definitions in patterns, including nested constructors, literals and dependent proofs |
| [SectionUniverses](proofs/SectionUniverses.lean) | Independent universe choices for section instances, including two instances used by one declaration |
| [Destructuring](proofs/Destructuring.lean) | Typed introductions, nested tuple and constructor patterns, equality substitution and dependent fields |
| [Quantifiers](proofs/Quantifiers.lean) | Inferring types in `∀` and `∃`, bounded quantifiers, dependent arrows and families of instances |
| [Logic](proofs/Logic.lean) | Existential witnesses, conjunctions, disjunctions, negation, equivalence, `apply`, `refine`, `have`, `constructor` and bullet goals |
| [Tactics](proofs/Tactics.lean) | Named cases, induction hypotheses, `change` and `rw`. Other supported tactics include `intro`, `exact`, `assumption` and `rfl` |
| [Branches](proofs/Branches.lean) | `<;>`, `all_goals`, positional case bullets, `rename_i`, `simpa using` and `simp_all` |

`constructor <;> assumption` runs `assumption` separately on each new goal. Use parentheses to group steps, as in `cases h <;> (rename_i hp; exact hp)`. Branch scripts can also use each constructor's fields or induction hypotheses through `simp [*]`.

`by_cases` requires a decidable proposition. `split` branches on a conditional in the goal and introduces the corresponding hypothesis. `unfold` expands a named definition. The tactics support scoped subproofs such as `refine ⟨x, ?_, ?_⟩` followed by two bullets. They infer arguments from first-order constraints. More complex goals requiring higher-order unification, general simplification or backtracking between tactics can still fail. Both compilers evaluate only the chosen branch of saturated `if` expressions.

Bare `intros` introduces visible universal quantifiers and let bindings without unfolding definitions. Named `intros` introduces the listed binders.

`induction` can generalize dependent hypotheses, group alternatives and omit trailing names. `contradiction` recognizes disjoint constructor tags and incompatible local hypotheses. `rintro`, `obtain` and `rcases` share constructor patterns and nested tuples such as `⟨n, ⟨rfl, h⟩⟩`. Use `rintro (x y : Nat) rfl` to introduce typed variables and substitute an equality, or `obtain ⟨hp, hq⟩ := h` to unpack a conjunction. Alternatives can also split an inductive value, as in `rintro (_ | y)` for an option. The `rfl` pattern substitutes a variable in the goal and dependent hypotheses. `simp` uses a small set of built-in arithmetic and conditional rules, plus indexed rules from source and binary imports. Use `@[simp]` on a definition or on an equality theorem whose left side has a constant head. Leanox also generates checked equality lemmas for propositions, negations and equivalences with a constant-headed pattern. The generated theorem uses the original rule's priority and can be disabled by the original name. Higher priorities such as `@[simp 1100]` take precedence within a phase, with registration order breaking ties for identical patterns. In a `module`, expose definitions that clients should unfold.

`simp only [rule]` restricts rewriting to explicit rules. `simp [h]`, `simp [← h]`, `simp [*]` and `simp [-rule]` add a local equality, reverse it, use local equalities or disable a rule. `simp at h` transports the proof of a hypothesis. `simpa only [Nat.add_comm 1] using h` simplifies the target and the type of `h` with the same specialized lemma. `simp_all` can simplify nondependent hypotheses before it tackles the target. The simplifier can match a rule against just the function part of an application. With `funext` and `forall_congr` in scope it can also rewrite subterms under lambdas and quantifiers. The [binder tests](test/data/BinderChecks.lean) exercise nested rewrites, named arguments like `eq_comm (a := (0 : Nat))` and literal comparisons. The [proof examples](proofs/Simplification.lean) include conditional rewriting. The [two-module example](examples/Simplify/Main.lean) also works with Lean as the downstream client.

```sh
"$L" build -j 8 --oracle -I "$(lean --print-prefix)/lib/lean" -o _build/simplify examples/Simplify/Main.lean
```

The simplifier can rewrite the condition of a dependent `if` with `dite_cond_congr` when the new condition has a decision procedure. A subsequent `split` handles occurrences with the same condition together. Leanox still lacks general preprocessing of arbitrary propositions, scoped simp attributes, user-defined simplification procedures and full matching under binders. A proof can still require an explicit rewrite or a separate proof of a side condition.

Both compiler backends support `@[inline]`, `@[always_inline]`, `@[noinline]`, `@[inline_if_reduce]` and `@[macro_inline]` on definitions. The last form can keep a costly argument unevaluated. Leanox preserves these annotations in binary modules. The kernel export format omits them, so use native source or a binary module when evaluation order matters. The optimization heuristics differ from Lean's. The native compiler can run single-accumulator arithmetic loops with machine integers and fall back to arbitrary precision on overflow. See [the compiler notes](ARCHITECTURE.md#executable-code) for limits on expansion.

`panic!` and `unreachable!` require an expected type with an `Inhabited` instance. In a proof they reduce to the default value. The OxCaml runtime prints a message with the declaration and source position to standard error and returns that value. Concurrent diagnostics can arrive in any order.

Structure fields declared with square brackets can be synthesized from instances. For example, [SectionUniverses](proofs/SectionUniverses.lean) defines `Pack α` with an explicit element and a `[sample : Sample α]` field. Both `⟨a⟩` and `{ elem := a }` use the section instance. A later declaration can specialize the inferred universe of `α` without changing the surrounding section.

For a structure with `high : Nat := low + width`, the literal `{ low, width := 7 }` takes `low` from the context and computes `high` from the supplied values. The update `{ w with low := 2 }` keeps the old `high`. Defaults can refer to later fields with explicit types. A field with an inferred type becomes available to subsequent defaults. Leanox checks missing and duplicate fields and rejects cycles when filling defaults. Empty braces can also use `EmptyCollection`. Field lookup follows parent projections in imported binary modules. Declaring structures with `extends` and running tactic defaults at the call site remain unsupported.

`deriving Inhabited` tries constructors in order, using field defaults and existing instances. If none succeeds, it retries with `Inhabited` assumptions on type parameters and keeps only those it uses. This supports non-indexed types such as `Slot α` in [Defaults](examples/Defaults.lean), whose empty constructor works for every `α`. Independent consecutive families deriving the same classes can run in parallel within one file.

`deriving DecidableEq` builds checked instances for single non-indexed data families with type parameters, independent fields and direct recursion. Field types need equality instances. Derived instances are available to later commands and downstream Lean clients. Executable clients need an `--ir` entry that reaches the instance, as in [the interpreter tests](test/ir.py).

For a single non-indexed inductive with independent fields and direct recursion, `deriving BEq, ReflBEq, LawfulBEq` generates the comparison and proofs of reflexivity and soundness. Unequal constructors compare false. Matching constructors compare data fields in order, skipping proofs. Field types need corresponding instances. The generated proofs use the selected comparison, including the dictionaries for type parameters.

For `deriving Repr, Hashable`, the native frontend supports individual records and inductives, including direct recursion and indexed families. A printer skips implicit constructor fields and displays proofs as `_`. A hash combines the constructor number and the hash of each field in order, including implicit fields. Each field that needs a dictionary must have an instance in scope. The bundled prelude has printers for natural numbers, Booleans and options. Other instances may require additional imports. Mutual, nested and higher-order recursion remain unsupported by these two derivations. The display example runs in the OxCaml backend. The Lean interpreter backend cannot yet execute this example because of unsupported data layouts.

The frontend infers simple implicit parameters in declaration signatures, including type variables in `(xs : List α)`, natural indices in `(i : Fin n)` and dependent families such as `β : α → Type v` in a `Std.DTreeMap` signature. For `v : Option Nat`, a hypothesis `v = some x` can introduce `x : Nat` implicitly. The frontend cannot infer arbitrary dependent types. Use `set_option autoImplicit false` to disable automatic binding. The parser accepts Boolean `linter.*` settings without running Lean's linters.

Native `section` and `namespace` blocks save and restore local bindings. Use `open Std.Format in` to open a namespace for a single command. Definitions generalize over variables used in their types and values. Theorems choose parameters before elaborating the proof. When a type constructor such as `Id` in a section instance has an unconstrained universe, each declaration can specialize it through local instance search. Unconstrained levels stay polymorphic. Parallel jobs rebuild the affected local context independently. Declare parameters of inductive families explicitly. For an overloaded root name and declarations brought into scope by `open`, Leanox tries the applications against the arguments and expected type. Multiple successful candidates give an ambiguity error. Section variable rebinding, `open scoped` and many syntax extensions are unsupported.

[Resolution.lean](proofs/Resolution.lean) shows `open N (a b)`, `open N hiding a` and `open N renaming a → b`. The last form opens only the renamed declarations. Ordinary opens skip `protected` declarations. An explicit selection or rename can still access them. `export N (a b)` adds aliases in the current namespace, including for downstream modules. Use `in` with `open`, `include`, `omit` or a supported `set_option` to limit changes to one command. These prefixes can be nested. The parser validates the local target and comment of `add_decl_doc`. Documentation text is not stored in the output binaries.

A single backtick quotes a name literally. Two backticks resolve a global declaration in the current namespace and open namespaces. A local variable with the same name does not affect this lookup. For example, inside `Names`, ``` `exampleValue ``` has one component and ``` ``exampleValue ``` resolves to `Names.exampleValue`. Use `«a.b»` for a string component containing a dot. `decl_name%` gives the current declaration name. Name patterns can share a match with `.str` and `.num`. A string or character pattern can share a column with variables and wildcards, but mixing these literals with constructors in the same column is unsupported.

Array literals and patterns use `#[x,y]`. The elaborator resolves `xs[i]`, `xs[i]'h`, `xs[i]?` and `xs[i]!` using the selected indexing instance. For an omitted proof, it tries a matching hypothesis and `decide`. Supply an explicit proof for bounds requiring additional reasoning. Out-of-bounds `Array` access with `!` prints an error and returns the instance default. The OxCaml executable omits Lean’s native backtrace. The last argument to an application can be an unparenthesized `fun` or `do` block.

Use `if let some x := value then x else fallback` to introduce a pattern variable in the success branch. In a `do` block, `if let h :: _ ← action then return h` first runs the action. A successful action returning an empty list falls through. A failed action follows the monad’s failure behavior.

Give a `do` block an expected monadic result type. Leanox supports `let x ← action`, nested `←` in expressions, tuple and constructor patterns, alternatives such as `let x :: _ := xs | return 42`, early returns in guards, `unless` and final `if` or `match` expressions. Intermediate actions without a binder must return `Unit`. Nested actions run left to right. Boolean comparisons use `==` and `!=`, while `≠` produces a proposition.

The elaborator uses the selected `Bind` and `Pure` instances. It can insert a `MonadLiftT` lift or convert a returned value using `CoeT` when the environment supplies the instances. The small standalone prelude also supports direct `CoeOut` and `Coe` conversions. References, field accesses and applications support coercions when the expected type is known, including `Fin n` to `Nat`. With the relevant Lean imports, `throwError` and `throwErrorAt` accept interpolated messages such as `throwErrorAt stx "invalid value {x}"`. Exception handlers, arbitrary control flow and coercions requiring general higher-order inference remain unsupported.

[Loops](examples/Loops.lean) shows `let mut`, assignment with `:=` or `←`, and `for x in xs do`. For a membership proof use `for h : x in xs do`. A loop can unpack a pair, carry several variables and use `break`, `continue` or an early `return`. Use a single collection per loop. Multiple parallel iterators in one header, loop invariants and `while` are unsupported. Use explicit types when iterator selection depends on defaulting.

The standalone frontend loads the list, array and option iterators only for sources that use loops. This brings in `propext`. Range syntax such as `[:n]` or `[2:n:3]` also imports `Quot.sound`. These extensions fail `--no-axioms`. Explicit preludes must supply their own iterators. For a compiled example run

```sh
"$L" compile --native --oracle -j 8 -o _build/loops examples/Loops.lean Loops.stride Loops.nested
printf '%s\n' '["Loops.stride",12]' '["Loops.nested",16]' | _build/loops --batch -j 8
```

The outputs are `26` and `59` in request order. Iterations within one stateful loop run sequentially. Independent calls can use different domains. The [loop tests](test/loops.py) compare 305 results with Lean. See [timings](BENCHMARKS.md#stateful-loops).

The [interpolation example](examples/Interpolate.lean) uses `s!` for strings and `f!` for formatted output. `m!` requires the Lean message types. Interpolated expressions can contain other strings, nested interpolations and record literals. The extended prelude below pulls in `propext` through the library's string operations. [Tests](test/interpolate.py) compare 1,878 interpolations and 938 string joins against Lean on one and eight domains. See the [interpolation benchmark](BENCHMARKS.md#string-interpolation) for timings.

```sh
sh tools/prelude.sh instAppendString instToStringString instToStringBool Std.ToFormat.format Std.instToFormatString instToFormatOfToString > _build/strings.ndjson
"$L" compile --native --prelude _build/strings.ndjson -o _build/strings examples/Interpolate.lean Interpolate.describe
echo '["Interpolate.describe","sample",12,true]' | _build/strings --batch -j 8
```

A call such as `digits 1 3 (b := 2)` reserves `b` and passes the positional arguments to `a` and `c`. With `digits (b := 2)`, the result waits for `a` and `c`. Explicit parameters accept defaults such as `(step := 2) (stop : Nat := start + step)`. Use `@` to leave defaults unapplied. Named calls work on declarations with known parameter names, including the bundled prelude and binary imports. They can fail on local functions, generated binders and custom NDJSON imports. Tactic defaults written with `:= by` in source declarations remain unsupported.

Functions can define helpers with `where` or `let rec`. For example, `Helpers.affine` calls `finish n`, which uses a sibling helper `mul` and captures the outer `scale` and `offset`. The generated function `Helpers.affine.finish` takes those captures before `n`. You can also call it directly. These commands both return `39`.

```sh
"$L" eval --native examples/Helpers.lean Helpers.affine 4 3 9
"$L" eval --native examples/Helpers.lean Helpers.affine.finish 4 3 9
```

Use a result type for recursive helpers. For some equation helpers the expected result and the arguments at a direct call supply enough information to omit the signature. Independent definitions can elaborate on separate domains. Helpers in one declaration are processed in dependency order. Cycles between siblings, local declaration attributes and `where finally` are unsupported. The [local recursion benchmarks](BENCHMARKS.md#local-recursive-functions) show when distributing compiled calls across domains helps.

For data families that support elimination into arbitrary sorts, Leanox generates `ctorIdx` and `noConfusion` definitions when the prelude supplies their dependencies. Families with several constructors also get `ctorElimType`, `ctorElim` and a specialized `elim` for each constructor. Leanox uses the checked definition of `ctorIdx`. It omits Lean’s unsafe `ctorIdx._impl` runtime replacement.

The native parser accepts natural-number values for `set_option maxRecDepth` and `set_option maxHeartbeats`, including nested `in` scopes. These settings control standard Lean's elaborator. LeanOx validates their syntax and keeps its own `--fuel` limit unchanged.

Use `set_option genCtorIdx false in` before an inductive declaration to suppress its constructor index and the eliminators that require it. The name `ctorIdx` is then available for a custom definition. Both `injection` and `contradiction` need a constructor index to distinguish constructors of these families. [NoConfusion.lean](proofs/NoConfusion.lean) demonstrates custom indices for an enum and an indexed family, and checks that the next type gets its usual index.

The tactic `injection h` closes a goal when `h` equates different constructors. For equal constructors, `injection h with h₁ h₂` introduces field equalities and tries to solve the goal by assumption. It skips proof fields. See [NoConfusion.lean](proofs/NoConfusion.lean) for examples with dependent types, polymorphic data and nested applications.

A term `match` can specialize later arguments whose types depend on the scrutinee, including implicit arguments and proofs. Use `match (generalizing := false)` to keep them fixed. In a `do` block use `match (dependent := true)` for dependent matching. See [Branches.lean](proofs/Branches.lean).

Use `@[match_pattern]` on an exposed definition to match on its expansion. Leanox handles constructor trees, string and natural literals, and explicit pattern arguments used once each. It can read and write the tags in `.olean` files. Implicit constructor fields and definitions that need a concrete input to reduce remain unsupported in this expansion.

For ordinary pattern matches on a nested or mutually defined family, Leanox can use that family's `casesOn` eliminator. Induction requiring several motives still needs an explicit recursor. Recursive calls must correspond to a recursive field of the first constructor split in a definition with a result type. Natural number equations also support nested successors such as `n + 2`. General well-founded and mutually recursive functions, multiple motives in pattern matching and arbitrary index constraints remain unsupported. The argument solver uses first-order constraints from supplied arguments and expected types. Supply universes and use `@` for explicit applications when inference is insufficient. String literals accept UTF-8, common escapes, `\xHH`, `\uHHHH` and line gaps.

An unnamed `instance : Measure Nat` can be referenced as `instMeasureNat`. A second such instance gets the suffix `_1`. Methods can use equations with constructor patterns. When the expected type is a function, the return type can determine the namespace of a constructor like `.ok` in `def success : Nat → Except String Nat := .ok`. With a known expected type, numerals can select a custom `OfNat` instance. The `++` operator uses `HAppend`, so operands can have different types or lengths. The `^` operator uses `HPow`, including integer powers with natural exponents. The frontend also accepts `f ∘ g`, `nomatch x` for a single empty inductive scrutinee and omitted binder types like `{α}` when the signature gives enough information.

With a known predicate `p : α → Prop`, both `∀ x, p x` and `∃ x, p x` can infer the type of `x`. The forms `∀ x ∈ xs, p x` and `∃ x ∈ xs, p x` use implication and conjunction respectively. Leanox also supports `∉`, `≠` and order bounds. Supply a type when no single use determines the domain. For dependent argument types, write `(i : Nat) → p i → Prop`.

The class fragment supports local instance parameters, named and anonymous instances and recursive search over matching result types. A missing `outParam` or `semiOutParam` can be inferred from a dictionary. In [Outputs](examples/Outputs.lean), `Decode α β` determines `β` before search tries `Measure β`, even though the measure appears first. The `ReadKey α β` example also infers the `Key β` instance that depends on this output. Search can retry a different output when a later prerequisite fails. For a method with `m : Type → Type`, Leanox can infer a field-local implicit `α` from `m α`.

Search has a depth limit of 32 and shares the declaration's step budget. Global candidates are ordered by priority, then by how specifically their argument patterns match, then by most recent registration. The solver lacks Lean's complete unification, tabled search, scoped attributes and heterogeneous operator handling. Arithmetic infix notation uses homogeneous classes, with natural powers. The default comparator for natural-number `List.mergeSort` uses `Nat.ble`. Other generated tactic defaults generally require explicit arguments.

Use `verify` for Lean syntax outside this fragment. With no roots the bridge selects safe non-internal declarations from the source file. Explicit names select roots from the resulting environment. Dependencies can come from imported modules on Lean's normal search path. Run this command only on trusted source, as elaboration can execute code. Full native support for macros, type classes, tactics, the compiler, runtime, Lake, language server and the module system remains unfinished. No Mathlib build or self-hosting claim is made.

## Checking and trust

The kernel implements universe comparison, dependent type inference, substitution, beta, delta, zeta and recursor reduction, proof irrelevance, function and structure eta, projections, quotients and literal arithmetic. It checks declarations against their original prefix. Parallel checks can speculate on earlier declarations, and the whole run fails if any check fails. The one-shot commands check the entire environment on each invocation. The optional resident server additionally trusts its dependency tracking and cache validation. Use a fresh `check` or `native` invocation for an independent run.

Leanox reconstructs eliminator types and computation rules from the inductive families and constructor signatures. It compares them structurally with the supplied terms and checks field universes, positivity, uniform parameters, metadata and quotient signatures. Native elaboration uses the same recursor generator. The NDJSON writer preserves kernel terms and the explicit, implicit, strict implicit and instance positions on declaration types. It erases binder names. The kernel export omits user class and instance registrations and record field metadata. Native elaboration reads these entries from binary modules. For NDJSON and the bundled prelude it uses a separate catalog of `Init` metadata. See [implementation notes](ARCHITECTURE.md) for regeneration instructions.

Leanox compares built-in natural operations, literal representations and their computational dependencies with the pinned `Init` declarations of Lean 4.37.0, or of 4.38.0-rc1 for that version's files. This matters because a redefined addition could give different answers when unfolded and when evaluated on literals. The [altered-addition fixture](test/data/altered-add.ndjson) demonstrates a proof of `0 = 1` using this discrepancy. Leanox rejects the altered definition. A custom prelude or another Lean version can be rejected even when its definition computes the same function. The comparison is structural. See [primitive validation](ARCHITECTURE.md#primitive-validation).

**This is an experimental checker.** Use exports from a trusted toolchain. The reference data, arithmetic implementation, nested positivity and conversion still need independent review. The CLI reports counts of axioms and inductive or quotient declarations. Axioms, including Lean's `sorryAx` when present, are assumptions. Use `--no-axioms` to exclude them and `--oracle` for independent replay. Even when both kernels accept an export, the elaborated proposition may differ from the intended one. The reader and work limit provide no security boundary.

### Proofs

- [Operators.lean](proofs/Operators.lean) checks thirteen laws for `Option` operators, membership, divisibility, heterogeneous division and list notation. [The operator test](test/operators.py) compares 126 compiled evaluations against Lean on one and eight domains, including unused branches that would exceed the runtime power limit. The `Nat` instances for `&&&`, `|||` and `^^^` require `propext` and are tested with an extended prelude.
- [Loops.lean](proofs/Loops.lean) proves by induction that accumulating with a list loop agrees with `List.foldl`. Further theorems cover `break`, `continue`, early return and an empty input.
- [Actions.lean](proofs/Actions.lean) proves the two constructor equations and associativity of `Option` sequencing for types in any one universe. It covers the fallback of a monadic `if let`, early return behavior and which error wins when sequencing two `Except Nat Nat` values. These proofs cover the elaborated expressions. They leave the compiler optimization unverified.
- [BooleanEquality.lean](proofs/BooleanEquality.lean) proves that Boolean equality returns true exactly when two recursive trees are equal, assuming lawful comparisons for the element types. The trees have arbitrary depth and two independent element universes. It also checks the derived laws for an enumeration and for a record containing a proof field. Both kernels check Leanox’s generated proofs with zero axioms. Compiled tests cover 2,148 comparisons, including a user-supplied parity test and every pair in a ten-constructor enumeration.
- [ArrayChunks.lean](proofs/ArrayChunks.lean) proves that joining mapped or filtered chunks in order gives the same array as processing their concatenation. It also proves that splitting an array at multiples of any positive chunk size and clipping the last slice preserves the full input.
- [ArgumentOrder.lean](proofs/ArgumentOrder.lean) proves that removing reserved slots after inserting named values recovers the original sequence of positional inputs in a model of explicit argument placement. Tests compare the compiled model with the elaborated calls for all 1,024 layouts of ten fully supplied parameters.
- [Batches.lean](proofs/Batches.lean) proves that two arbitrary lists of successful checks can be joined, split and swapped. [Native.lean](proofs/Native.lean) gives the corresponding pair proofs.
- [Closure.lean](proofs/Closure.lean) proves that every dependency-closed set containing the roots covers all reachable declaration groups. Searching two sets of roots separately and taking the union reaches exactly the same groups as searching their union.
- [Inlining.lean](proofs/Inlining.lean) proves that substituting a natural literal preserves evaluation in a model with nested bindings, addition and conditionals. Tests compare the compiled model with the OxCaml substitution routine on 3,840 variable, depth and value combinations. A second theorem proves that restarting an arithmetic loop preserves its result if each fast step either gives the exact result or requests a restart.
- [Instances.lean](proofs/Instances.lean) models the order of instance registrations. It proves that publishing consecutive batches separately preserves the result, that higher priorities stay ahead and that the newest candidate wins when priority and the modeled specificity agree. It also proves that filtering candidates preserves the first success if every discarded candidate would fail. The retry theorem shows that exhausting a prefix leaves the first success in the suffix unchanged. Tests compare the compiled model with the OxCaml implementation on 3,280 registration sequences, 9,331 filtered searches and 1,020 searches with a dependent prerequisite. The proof assumes the filtering condition and leaves the implementation of type matching unverified.
- [Incremental.lean](proofs/Incremental.lean) proves a reuse rule for a deterministic query whose next read depends on earlier answers. Agreement on the original path implies equal results.
- [Interpolation.lean](proofs/Interpolation.lean) proves that accumulating a nonempty sequence of converted strings from the left gives the same result as concatenating the pieces from the right. The proof allows arbitrary conversions.
- [Resolution.lean](proofs/Resolution.lean) checks that renaming preserves a recursive call and constructor case analysis, and that quotation resolves the original name. Its proofs exercise temporary section hypotheses and implicit parameters of records and inductive types.
- [LocalRec.lean](proofs/LocalRec.lean) proves that a local fold capturing its step function agrees with an explicit fold for arbitrary element and accumulator types. It proves the same digit calculation for `where` and `let rec` and the repeated-addition formula for both operand orders. [Tests](test/helpers.py) compare 6,264 calls with Lean and 120 large and boundary cases with independent integer arithmetic on one and eight domains.
- [NameParts.lean](proofs/NameParts.lean) proves both round trips between a name and a list of text or numeric components, and proves that distinct names have distinct encodings. The [executable test](test/names.py) sends 269 names through the compiled model and the JSON adapter. It also compares 2,085 results with standard Lean on one and eight domains.
- [Modules.lean](proofs/Modules.lean) imports the batches model and proves that checking a shared dependency once and swapping its two clients preserves success for fixed job outcomes.
- [Induction.lean](proofs/Induction.lean) uses the generated eliminator for a unary datatype to prove that recursive copying is the identity.
- [Equations.lean](proofs/Equations.lean) proves that flattening two consecutive groups of batches separately and concatenating the results preserves element order.
- [Ownership.lean](proofs/Ownership.lean) proves that the reference operations planned for one owned value keep it alive through every use and leave zero references at the end. Tests compare the compiled model with the OxCaml pass on all 2,047 borrow and consume sequences of length at most ten. The proof covers straight-line use of a single value.
- [Relocation.lean](proofs/Relocation.lean) proves that fixing each pointer at the final chunk origin agrees with two successive relocations. This model assumes the pointer positions are known and arithmetic does not overflow.
- [OpenSubstitution.lean](proofs/OpenSubstitution.lean) proves that substituting an expression with free variables preserves evaluation under nested binders in a model with variables, addition and local bindings. The ladder theorem compares repeated substitution with accumulating arguments in an environment, including arguments that depend on earlier binders. The OxCaml tests check for variable capture at several depths.
- [Bulk.lean](proofs/Bulk.lean) proves that replacing any list of closed arguments in one traversal agrees with sequential substitution on a model of variables, applications and binders. The test suite also compares `Term.instantiate_prefix` with repeated `Term.inst` calls on 1,026 inputs.
- [NoConfusion.lean](proofs/NoConfusion.lean) proves that distinct colors and packet constructors cannot be equal, and recovers payloads and indexed tails from constructor equalities.
- [Tactics.lean](proofs/Tactics.lean) uses structural induction to prove identity properties over naturals and lists.
- [Arithmetic.lean](proofs/Arithmetic.lean) proves that addition agrees with a `Nat.rec` specification and establishes multiplication and power identities involving zero and one.
- [Fold.lean](proofs/Fold.lean) proves an invariant for the iterative loop used to implement natural-number recursion and its equivalence to `Nat.rec` in a Lean model.
- [Logic.lean](proofs/Logic.lean) exercises constructive proofs of equivalence, disjunction and existence with multiple subgoals.
- [Scheduler.lean](proofs/Scheduler.lean) proves that for a positive grain every live index has a unique chunk and offset. It also proves coverage, bounds safety and disjoint writes for the ranges used by `Parallel.init`. The executable tests compare 10,642 counts and ranges with the compiled model. To run both kernels on the proof, use `make prove-scheduler prove-arrays JOBS=8`.
- [Visibility.lean](proofs/Visibility.lean) proves that a hidden dependency stays hidden along a single import path and that access to a signature never becomes full access farther down that path. Tests compare the compiled model with the OxCaml rule on 10,922 paths through length six.
- [Representation.lean](proofs/Representation.lean) proves the generated hash equations for an indexed chain and a record with a proof field, and the printer equation for the empty chain. [The runtime comparison](test/display.py) checks 1,893 results against Lean on one and eight domains.
- [Simplification.lean](proofs/Simplification.lean) proves the two transport rules for an arbitrary predicate using `Eq.rec`. The examples use nested rules, local assumptions, ordered commutativity and a conditional rule that infers the contents of an `Option`. Both kernels check the generated equality transports with zero axioms.
- [Kernel.lean](proofs/Kernel.lean) proves positivity and preservation of evaluation by the universe simplifier's `max` and `imax` rules, which are Lean's own. It also proves agreement and cancellation for natural number offsets sharing a common base. Run `make prove-kernel JOBS=8` to elaborate it in OxCaml and check the result in both kernels. The compiled test compares 1,600 structural simplifications with `Level.imax` and checks 6,400 evaluations against the unsimplified expression.

Run `make -j 2 native-proofs JOBS=4` to elaborate all 42 files in [proofs](proofs) with LeanOx and check the generated terms with standard Lean. The target requires axiom-free environments for 33 files. Nine use additional library declarations. The imported library lemmas for `Kernel.lean`, `FunctionSquare.lean` and `Ordering.lean` depend on `propext`. Those for `Scheduler.lean`, `Loops.lean`, `FiniteDecision.lean` and `Interpolation.lean` depend on `propext` and `Quot.sound`. The environments for `ArrayChunks.lean` and `ListLookup.lean` additionally include `Classical.choice`. `make oracle` checks the sources with Lean and replays the exports with both kernels. The proofs do not establish that the OxCaml code implements the model, that the runtime is race-free, or that the kernel is sound.

Four reduction proof files cover [list operations](proofs/ListLookup.lean), [function squaring](proofs/FunctionSquare.lean), [ordering](proofs/Ordering.lean) and [finite decisions](proofs/FiniteDecision.lean). Run `make -j 2 prove-reductions JOBS=4` to elaborate these with standard Lean and replay their exported declarations through the LeanOx checker. Run `make native-reductions JOBS=4` to elaborate all four proofs with LeanOx and ask standard Lean to check the resulting proof terms. These proofs establish equations used by the reductions. They leave verification of the OxCaml implementation open.

## Reproduction

### Compare the reference kernels on macOS

With the Rust toolchains for the two checkouts installed, run

```sh
tools/pull-references.sh
make bench-references MODULE=Lean JOBS=8
make bench-references MODULE=_ref/arena/_build/tests/init.ndjson JOBS=8 ROUNDS=6
```

Use an existing NDJSON export for the second comparison. The target
builds release binaries, records the revisions, warms each checker once
and rotates the starting order. It reports minimum and median wall time,
peak resident memory and retired instructions. An installed module uses
LeanOx with caching disabled and slean with `--cold-proofs`. Declaration
counts differ, so the report includes each checker's verdict.

For NDJSON all three checkers read the same file. Gruszka includes
packing in its time. Add `PACKED=1` with `susz` installed to also measure
a fresh Susz file with packing outside the timer. The default checkouts
are `~/src/lean/slean` and `~/src/lean/gruszka`. Override them with
`SLEAN` and `GRUSZKA`. Set `SLEAN_TARGET` to reuse a separate Cargo
target directory.

### Check source coverage

`make check-headers JOBS=8` compares the parsed headers of all 2,419 installed `Init`, `Std` and `Lean` sources against their official binaries, including 10,523 ordered imports and their flags. This check stops before parsing declarations.

`make source-coverage` reports how far the standalone parser gets through these same files. It writes a declaration count or the first syntax error per file to `_build/source-coverage.tsv`. The report in `_build/source-coverage.md` groups the results by package and lists the most frequent first errors. The parser reaches the end of 485 files (20.0%), of which 258 contain declarations. A successful parse does not imply correct syntax interpretation or successful elaboration.

`make check-stock` builds [147 unchanged source files](test/stock.py) with installed binary dependencies, replays their declarations in Lean and compares 1,446 selected public signatures with the official binaries. These include `Fin.log2`, `Option.map_injective`, `Option.get!`, `Std.Iter.empty`, `Vector.iter`, `Std.Time.DateFormatSymbols.enUS`, `Lean.Meta.FVarSubst.find?`, `Std.Slice.iter`, `optionCoe`, `instHashableNat`, `Float.Model.instReprUnpackedFloat`, `Float.Model.Format.Valid.eq_packedNaN`, `Lean.LBool.instToString`, `Lean.instBEqLOption`, `Std.AtomicT`, `Lean.NameMap.filterMap`, `Std.Tactic.BVDecide.LRAT.check_sound`, `Lean.PPContext.opts._default`, `Lean.Elab.Term.instInhabitedMatchAltView`, `Lean.Meta.MonadSimp.withNewLemmas`, `Lean.markBorrowed`, `Lean.removeRoot` and `Lean.Meta.Sym.Arith.instToExprExpr`. It checks declaration kinds, types up to universe parameter names, leading binder kinds and direct imports. The comparison normalizes universe expressions for `instHashableProd`, `Std.DTreeMap.toList_iter`, 13 iterator signatures from `HashMap` and `DHashMap` and five signatures from `LRAT.Actions`. Lean checks eight more `DHashMap` signatures by kernel conversion, including the two step lemmas for association lists. Four `toList_copy_dropEnd` and `toList_copy_takeEnd` signatures in `Init.Data.String.Lemmas.TakeDrop` use `Nat.sub` in Leanox where Lean uses `HSub.hSub`. Lean's kernel checks that these types are definitionally equal using only the module's imports. The suite also checks all 18 theorems in `Init.Data.List.Nat.Prod` and `Init.Data.Vector.Nat`. Nine signatures match structurally and nine require conversion of arithmetic operations. For the 36 theorems in `Init.Data.Array.Nat` and `Init.Data.Array.Int`, 13 match structurally and 23 require kernel conversion. All 14 public signatures in `Init.Data.String.Lemmas.Search` match structurally, including the two generated simp proofs. All four signatures in `Init.Data.Int.DivMod.Pow` also match structurally. Two of the four checked signatures in `Std.Data.DHashMap.Internal.HashesTo` match directly and two match after universe normalization.

Use `make check-stock JOBS=12 STOCK_WORKERS=3` to run three modules concurrently with four domains per module. The default is one module at a time. The runner divides the job budget across workers and respects smaller `LEANOX_MAX_DOMAINS` and `LEAN_NUM_THREADS` limits. By default each module has its own source and output directories. Add `STOCK_BATCH=8` to share dependency checking across groups of up to eight independent sources. In this mode the job budget is split across groups. The runner checks the installed import graph before grouping and keeps direct and transitive dependencies in separate builds. Standard Lean still replays each module against its own imports.

To split a run between two hosts, use the same checkout, Lean toolchain and batch size on both. For example, run `make check-stock JOBS=6 STOCK_WORKERS=2 STOCK_BATCH=16 STOCK_SHARD=1/2` on one and `make check-stock JOBS=12 STOCK_WORKERS=3 STOCK_BATCH=16 STOCK_SHARD=2/2` on the other. The runner assigns alternating builds to the two hosts. With these settings a [two-host run](BENCHMARKS.md#batch-size-and-repeated-checking) checked 138 modules in about 197 seconds with both compilers ready. The larger batches cut repeated work by 208,306 declaration checks compared with a batch limit of eight. In a [135-module comparison](BENCHMARKS.md#worker-counts-and-placement) with six two-domain workers on the second host, the split took about 275 seconds. The same two shards took 520 seconds when run sequentially on that host. Check that the plan hashes match and every shard succeeds before counting a full run. The hash covers the ordered groups and comparison arguments. It does not identify the compiler binary. Pass `--plan` to `test/stock.py` to print the assigned modules grouped by build without running them.

A separate [module test](test/module_writer.py) builds 16 data families with both compilers and compares 107 generated signatures and bodies. It also imports Leanox output in Lean to check `injection` on indexed, mutual and nested families.

The suite checks 37 signatures in `Init.Data.ToString.Basic`, with universe normalization for seven. Of the 34 definitions, 22 have structurally matching bodies and 12 agree by kernel conversion. Lean checks the local `ToString` inductive block and its recursor rules before comparing terms that use them. The reference module also exports nine helpers absent from Leanox, including the matcher used by `instToStringDecidable`. Both definitions in `Std.Data.Iterators.Producers.Monadic.Vector` have matching signatures and bodies. The private and public views both register `Vector.iterFromIdxM` as a pattern.

All four definitions in `Std.Data.TreeSet.AdditionalOperations` have matching signatures and bodies. The lookup functions take a proof that a suitable key exists in the tree. Leanox infers the key type through the membership instance.

The suite checks all 15 signatures and 12 bodies in `Lean.Server.Test.Refs`. The module imports `Init.Prelude` privately, so its public `Test6` gets `recOn` while `casesOn` is unavailable. The tests switch an import between private and public and check the resulting helpers against a clean build on one and four domains.

The suite checks all 45 signatures for `Lean.Server.FileSource`, 33 instance bodies and the exported `fileSource` alias. It also compares the bodies of `ctorIdx`, `noConfusionType`, `noConfusion` and `mk.noConfusion` for this class and both `Std.Iter.Total` and `Std.IterM.Total`. For the three-way enum `Lean.LBool`, it compares eight construction bodies, including each constructor’s `elim`. The tests compare the five aliases of the declaration-free `Lean.Meta.Tactic.Grind.SynthInstance` module and the protected name `Int.repr` on both public and private interfaces.

For `Task.mapList`, `Lean.Meta.Sym.DSimp.dsimpForall` and `Lean.Meta.Sym.DSimp.dsimpLet` the comparison also checks that the generated `go` functions are private and that their parameter types, binder kinds and universe arities agree with Lean. The recursive implementations of the helpers use different recursors. The public definitions calling them agree structurally.

For `Lean.determineLakePath` the suite checks a proof of equality between the two complete definitions. The implementations use different pattern matchers for the `LAKE` environment variable. The proof covers both `none` and `some path` for an arbitrary string, without executing the IO action.

The bitvector append test checks nine signatures and compares the body of `Std.Tactic.BVDecide.BVExpr.bitblast.blastAppend` by kernel conversion. Leanox specializes `rw + lw` to `Nat.add`. Before comparing the constructor, recursor and computation rules, Lean's kernel verifies that the reference implementation's exact `HAdd.hAdd` instance for natural numbers reduces to the same operation.

The suite compares 714 definition bodies structurally up to universe parameter names, including `Std.Tactic.BVDecide.BVPred.blastGetLsbD`, `Std.Tactic.BVDecide.BVExpr.bitblast.blastNot`, four handler constructors and updates from `Std.Http.Server.Handler`, 236 from `Std.Time.Format.Modifier`, 69 from HTTP body length, HTTP version, HTTP/1.1 events and messages, and LRAT actions, all nine stream instances in `Init.Data.Range.Polymorphic.Stream` and twelve definitions each in `Init.Data.Hashable` and `Std.Http.Data.Body.Basic`. Lean’s kernel also checks definitional equality for `Std.Tactic.BVDecide.BVExpr.bitblast.blastReverse`, `Std.Tactic.BVDecide.BVPred.mkEq`, `Fin.instMin`, `Fin.instMax`, `Float.Model.UnpackedFloat.roundToInt`, `Lean.LocalDecl.ppAsBinder`, `Lean.Meta.Sym.mkSimprocFor`, `Lean.Meta.Grind.mkLetOfMap`, `Lean.Meta.compatibleCtors` and `Lean.Compiler.LCNF.getOtherDeclType`. For ten functions in the unpacked float model, the kernel checks the two implementations on all 616 combinations of input constructors and signs. It expands local helper definitions from the generated module before comparing division and square root. In particular `fma` has 343 combinations. The remaining fields stay symbolic. The suite checks 72 more constructor combinations across HTTP body length (10), version (40) and message direction (22). For `Message.Head.getSize` the signature and replay pass, but the receiving branch still differs under kernel reduction. Some terms still differ. For example, `readUTF8` uses a generated sparse matcher in Lean and a direct `Option.rec` in Leanox. Replay and matching signatures leave the equivalence of those bodies open. This is a sample of source compatibility. It does not rebuild the standard library from source.

```sh
make bench-scheduler JOBS=8
make bench-waves JOBS=8
make bench-names JOBS=8
make bench-helpers JOBS=8
make bench-interpolate JOBS=8
make bench-arrays JOBS=8
make bench-native JOBS=8
make bench-arguments JOBS=8
make bench-instances JOBS=8
make bench-actions JOBS=8
make bench-derive JOBS=8
make bench-simp JOBS=8
make bench-display JOBS=8
make bench-beq JOBS=8
make bench-defaults JOBS=8
make bench-modules JOBS=8
make bench-writer JOBS=8
make bench-ir JOBS=8
make bench-incremental JOBS=8
make bench-mixed JOBS=8
make bench-compiled JOBS=8
make bench-inline JOBS=8
make bench-build JOBS=8
make bench MODULE=Init JOBS=8
make bench-olean MODULE=Lean JOBS=8
make compare-olean MODULE=Lean
make compare-extensions MODULE=Lean
exporter="$(lean --print-prefix)/bin/leanexport"
"$exporter" Init -- Nat.add_comm Eq.symm List.append_assoc > _build/sample.ndjson
_build/default/bin/main.exe check --oracle _build/sample.ndjson
"$exporter" Lean > _build/lean.ndjson
_build/default/bin/main.exe check -j 8 _build/lean.ndjson
leanchecker --from-export _build/lean.ndjson
```

See [measurements](BENCHMARKS.md) and [implementation notes](ARCHITECTURE.md). The template revision is [slean b88a41d](https://github.com/vjeux/slean/tree/b88a41db64449c185dfcbd6ad9344b8466340dfc). See [NOTICE](NOTICE) for source and fixture attribution.

### Anonymous examples

LeanOx checks `example` alongside named declarations in the parallel dependency
graph. The example and its helpers are discarded after checking, including
the visibility check for a public signature in a module. An example can
produce data or a proof. The built-in `trivial` tactic tries local hypotheses,
reflexivity, contradiction and decision procedures, and handles True and
conjunctions. User-defined tactic extensions are outside this implementation.

```lean
example (p : Prop) (h : p) : p ∧ True := by trivial
example (n : Nat) : Nat := n + 1
```

### Native evaluation

`leanox native File.lean` evaluates closed, pure `#eval` expressions in the
same parallel dependency layers as definitions. It prints entry-file results
in source order after the kernel check. Temporary definitions stay out of
exports. For example, the following prints `42` and then `(true, 255)`.

```lean
def double (n : Nat) := n + n
#eval show Nat from double 21
#eval (true, 0xff)
```

The evaluator reduces terms with kernel fuel. Its built-in printers cover
natural and signed integers, unsigned machine integers, bit vectors, finite
indices, strings, booleans, Ordering, unit, products, lists, arrays and options when
the relevant definitions are available. It uses the host word size for
`USize` during evaluation only. General `Repr` instances, exact line wrapping
for arbitrary nested data, metaprogram execution and IO remain open.
Unsupported results produce a diagnostic. `--oracle` checks acceptance.
Compare stdout separately to verify printed values.

### Probing the slean frontend fixtures

Run this on a trusted checkout. The optional `--oracle` invokes standard Lean on
sources accepted by the native frontend and can execute code in the fixtures.

```sh
git clone https://github.com/vjeux/slean _ref/slean
git -C _ref/slean checkout b88a41db64449c185dfcbd6ad9344b8466340dfc
python3 tools/probe_slean.py _ref/slean _build/default/bin/main.exe -j 3 --oracle > _build/slean-probe.jsonl
```

At LeanOx `759cb20`, 450 of 452 unchanged files produced native diagnostics.
For 257 the first diagnostic pointed at a line containing `#eval`. The two
accepted files tested Verso docstrings with invalid embedded code. Standard
Lean rejected both. Some fixtures deliberately trigger diagnostics, so these
counts measure where parsing and elaboration stop. Checking expected messages
and evaluation output remains separate work.

At the initial native `#eval` checkpoint, the default probe produced 450 diagnostics.
Of the original 257 files, 139 now report a missing Lean import. The probe
does not supply the installed Lean library search path.

The default probe now produces 452 diagnostics. With `set_option doc.verso true`,
LeanOx elaborates inline `{lean}` code in declaration docstrings, including
expected types in the code or a quoted `type` argument. The two previously
accepted fixtures now report the same first type error location as Lean,
including CRLF input. Full Verso markup, code blocks, custom roles and
reporting all errors in one pass remain open. For ambiguous locations the
diagnostic points to the start of the code span.

For an exact output comparison on the unchanged slean big-number fixture,
run `sh tools/check_big_nat.sh` after the checkout above. This builds an
expanded Init prelude with two axioms and compares stdout at one and four
domains against standard Lean. It exercises large numeral patterns, literals,
arithmetic, shifts, casts and tuple formatting.

### Reusing compiled imports across source files

The batch probe checks independent entry files in order, with parallel
decoding, elaboration and kernel checking within each file. It retains one
decoded graph, validates paths and exact bytes on reuse, and starts each
source with fresh local declarations. A later file can reuse the graph even
after an elaboration error. With the pinned checkout above, run in Zsh.

```sh
dune build --profile release tools/probe_batch.exe
_build/default/tools/probe_batch.exe -j 4 -I "$(lean --print-prefix)/lib/lean" \
  _ref/slean/tests/lean/**/*.lean > _build/slean-batch.jsonl
```

Each JSON line records the source path, status, first diagnostic, import reuse
and elapsed seconds. This probe does not compare messages or evaluation output.
Before adding Ordering output, 451 of 452 fixtures produced diagnostics with Lean 4.36.0 imports.
Standard Lean also accepted the four examples in `meta/monad_simp_have.lean`.
A subsequent targeted run of `elab/derived_dec_eq_ord.lean` matched all 17
lines of standard Lean output. Reproduce it with the same pinned checkout.

```sh
file=_ref/slean/tests/lean/elab/derived_dec_eq_ord.lean
lean "$file" > _build/ordering.expected
_build/default/bin/main.exe native -j 4 -I "$(lean --print-prefix)/lib/lean" "$file" > _build/ordering.actual
diff -u _build/ordering.expected _build/ordering.actual
```

### Lean Kernel Arena

Development commit 68cf481 passed all 226 small and core exports and [all 46 performance exports](BENCHMARKS.md#finite-decisions) at the default kernel step budget. These figures cover the pinned suites below. The published alpha predates the performance work.

To run the optional bugs, corner cases, other and tutorial suites, use the pinned [Arena revision](https://github.com/leanprover/lean-kernel-arena/tree/b26c629ba938b3b664b6efdbd772785ed0fe93b6) with `uv`, Python 3 and Lean installed. Building fixtures runs upstream Lean code. The local runner checks the expected outcome of each export and reports cases that allow either verdict separately.

```sh
git clone https://github.com/leanprover/lean-kernel-arena _ref/arena
(cd _ref/arena && git checkout b26c629ba938b3b664b6efdbd772785ed0fe93b6 && uv run lka.py build-test 'bugs/*' 'corner-cases/*' 'other/*' tutorial)
make arena
# Optional larger exports, with the timeouts from the pinned Arena tests
(cd _ref/arena && uv run lka.py build-test init-prelude init std)
python3 tools/arena.py _ref/arena _build/default/bin/main.exe --suite core -j 6
# Optional performance suite
(cd _ref/arena && uv run lka.py build-test 'perf/*')
python3 tools/arena.py _ref/arena _build/default/bin/main.exe --suite perf -j 3
```

### Cedar

The development checker accepted the pinned Cedar formalization through both
the compiled module and the Arena export with four domains and the default
500,000 steps per declaration. The binary import reported 151,772 declarations,
13 axioms and zero errors. Standard Lean compiled the source. These checks
exercise the LeanOx kernel and importers.

Run from the repository root with the Arena checkout above, the pinned Lean and
`leanexport` on PATH. The export alone needs about 905 MB.

```sh
L="$PWD/_build/default/bin/main.exe"
arena="$PWD/_ref/arena/_build/tests"
mkdir -p "$arena"
git clone --no-checkout https://github.com/cedar-policy/cedar-spec _ref/cedar-spec
git -C _ref/cedar-spec checkout 326d93c24490c90607a3e257318e9c6a049c8116
(
  set -e
  cd _ref/cedar-spec/cedar-lean
  lake build +Cedar:olean
  "$L" check -j 4 -I .lake/build/lib/lean \
    -I .lake/packages/batteries/.lake/build/lib/lean \
    -I "$(lean --print-prefix)/lib/lean" .lake/build/lib/lean/Cedar.olean
  lake env leanexport Cedar > "$arena/cedar.ndjson"
)
python3 tools/arena.py _ref/arena "$L" --suite cedar -j 4
```
