# Verified OCaml libraries with Vermod

[Vermod](https://github.com/querygraph/vermod) owns the
[shared design](vermod/DESIGN.md), the Lean sources, proof requests,
negative examples and observation format. LeanOx owns the OxCaml
compiler, host conversions and clients. For another backend start with
[the build stages](vermod/DESIGN.md#implement-the-build-in-this-order)
and [application comparisons](vermod/DESIGN.md#compare-complete-applications).

## Run the OCaml adapter

Use the development switch in the Makefile, Python 3.10+ and the Lean
version named by [lean-toolchain](lean-toolchain).

```sh
make verified-modules
make verified-scheduler
python3 -B vermod/request.py
```

The first target verifies [the pin](vermod.lock) offline and exercises
the shared tools. Dune runs the [LeanOx adapter](tools/vermod_leanox.py)
for each [request](vermod/requests). It passes exports, mandatory proofs,
integer bounds and allowed assumptions to a single compiler invocation.
The compiler checks the proofs and emits the interface and implementation.
Request validation alone cannot authorize an export.

| Request | Generated OCaml | Checks |
| --- | --- | --- |
| [Quota](vermod/requests/Quota.json) | `Policies.Quota` | Both outcomes, machine bound and negative input |
| [Access](vermod/requests/Access.json) | `Policies.Access` | Records, variants, optional tickets and recursive rules |
| [Scheduler](vermod/requests/Scheduler.json) | `Plan` | Range proofs, stock kernel and parallel [client](examples/verified_scheduler/demo.ml) |

The policy rules use the built-in prelude. The [scheduler rules](examples/verified_scheduler/dune)
supply a [larger prelude](tools/scheduler.sh) and request stock replay.
The OCaml adapter only supports the 63-bit signed int profile for bounded
naturals. The [negative tests](test/verified_module.sh) compile shared
fixtures and check that errors leave the last good library intact.

Stock Lean checks [the expected results](examples/verified_access/parity.jsonl)
by definitional equality. The [OCaml adapter](examples/verified_access/parity.ml)
receives only calls. To compare another backend, run the same command
with its executable in the final position.

```sh
python3 -B vermod/compare.py examples/verified_access/parity.jsonl \
  _build/default/examples/verified_access/parity.exe
```

## Update the shared inputs

Ordinary builds need no second checkout. Edit contracts upstream in
`querygraph/vermod` under `shared/`. Review the revision and paths before
importing. From the LeanOx root, with a sibling checkout of Vermod, run

```sh
git -C ../vermod fetch origin
revision=$(git -C ../vermod rev-parse origin/main)
python3 -B vermod/sync.py ../vermod "$revision"
make verified-modules
git diff --stat
```

Commit the lock and all changed or added inputs together. The importer
preserves their paths, including `proofs/Scheduler.lean`, so the native
proof suite and generated library read exactly the same file. Compare
the pin and request fingerprints with the Rust build. Record each
backend's import closure and actual assumptions separately.
