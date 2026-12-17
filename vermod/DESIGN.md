# Vermod verified modules

Write the pure part of a component **once in Lean**, together with its laws.
Generate a typed library for each host from those same definitions. The
OCaml and Rust applications own I/O, storage, allocation and scheduling.
They should call the generated decision, transition or partition function
at the same point in their algorithms.

A backend pairs a Lean checker with a host language. The common layer
owns the Lean inputs, build requests, rejection examples and observations.
Each backend owns its frontend, kernel, proof audit, code generator, typed
boundary and host build. A new pair can use any internal representation
that satisfies the same checks. LeanOx with OCaml and slean with Rust
are the first two pairs. Rust API snippets illustrate the intended semantics.
The shared examples, proof requirements and [value cases](../examples/verified_access/parity.jsonl)
are concrete inputs for both implementations.

Start with [the shared inputs](#start-with-the-same-inputs) and
[build stages](#implement-the-build-in-this-order). For two implementations
of an application, see [the refinement law and examples](#compare-complete-applications)
and [the shared request format](#what-to-exchange-between-builds).

## What a successful build means

| Evidence | What it establishes |
|---|---|
| Kernel accepts the declarations | The named theorems hold in the checked environment under its assumptions. |
| Contract audit succeeds | Required statements reach every export and the transitive assumptions satisfy the chosen policy. |
| Schema and code generation succeed | The generator has a representation and implementation for the selected entries. |
| Host compiler accepts the library and client | The generated adapters compose at their declared host types. |
| Differential tests pass | The tested observations agree. This can expose a bad translation even when both kernels accept the proofs. |

The compiler, primitive implementations, codecs and host code remain
trusted. A theorem can mention a function and say very little about it.
Review the propositions. In particular, `bounded` proves an upper bound
on `grant`. A function that always returns zero also satisfies that bound.
The example therefore requires two further proofs. `withinLimit`
preserves the request when it fits, and `overLimit` returns the limit
otherwise. These cases specify the result for every pair of inputs.

## Start with the same inputs

Use one checkout or one content-addressed bundle. Preserve the bytes and
relative paths of every Lean file, including local imports. Pin
[lean-toolchain](../lean-toolchain), library revisions, elaboration options
and prelude inputs. Never maintain Rust and OCaml copies of the proofs.
If a frontend lacks a feature, share a small Lean wrapper or report that
the module is unsupported. Record the two compiler revisions separately.

Use [the three build requests](requests) as the authoritative lists of
fully qualified names. A bound proof is also a required proof. The table
below abbreviates namespaces for readability.

| Source | Public definitions | Required theorems | Policy |
|---|---|---|---|
| [Quota.lean](../examples/verified_access/Quota.lean) | `grant` | `bounded` as an integer bound, `withinLimit`, `overLimit` | `--no-axioms` |
| [Access.lean](../examples/verified_access/Access.lean), namespace `Access` | `canEdit`, `review`, `approvedTicket`, `permits`, `requireEditor` | `readerDenied`, `editorPolicy`, `readerReviewDenied`, `lockedDenied`, `grantedTicket`, `readerNoTicket`, `lockedNoTicket`, `editorTicket`, `singlePolicy`, `bothPolicy`, `requiredEditor` | `--no-axioms` |
| [Scheduler.lean](../proofs/Scheduler.lean), namespace `Leanox` | `chunks`, `bounds` | `covered`, `owner`, `disjoint` | Allow only `propext`, `Classical.choice` and `Quot.sound` in the dependency closure. Lean 4.37's `Nat.mul_add_div` needs `Classical.choice`, through well-founded recursion. Use [the scheduler prelude](https://github.com/querygraph/leanox/blob/verified-modules/tools/scheduler.sh). |

### Reproduce the shared checks

Run from `shared/` with Python 3.10+ and the pinned Lean toolchain.

```sh
python3 -B vermod/request.py
python3 -B -m unittest discover -s vermod
(cd examples/verified_access && python3 -B check_vectors.py)
lean proofs/Scheduler.lean
```

The request reader rejects duplicate keys, extra fields, unknown versions,
duplicate names, invalid source paths and mismatched toolchains. All fields
are required. Use dotted identifiers and paths of identifier components.
Exactly one policy applies. Set `noAxioms` to true with an empty list, or
false with a nonempty allow list. With integer bounds, specify the inclusive
host maximum as a canonical unsigned decimal string. Without bounds use
JSON null. Reject unsupported profiles before generating files. Compare
the printed SHA-256 digests across checkouts before comparing results.
They cover the literal request, entry file and toolchain pin only. Record
imports, actual toolchain version, options and prelude separately.

### Two useful ways to compare frontends

1. **One elaboration, two kernels.** Begin with the same NDJSON export.
   This isolates kernel replay, proof policy and lowering. LeanOx's
   verified CLI takes a source file. The export is a separate replay
   artifact made from the same inputs.
2. **Two elaborations, one source.** Run each frontend on the identical
   source bundle. Compare the resolved public types, theorem statements,
   assumptions and behavior. Different elaborators can choose different
   implicit arguments, instances or definitions. A source digest alone
   does not establish that the declarations agree.

For the first mode, build `slean-kcheck` in the pinned slean checkout
and run the following from LeanOx.

```sh
SLEAN=${SLEAN:-"$HOME/src/lean/slean"}
(cd "$SLEAN" && cargo build --locked --release -p slean-kcheck)
for m in Quota Access; do
  _build/default/bin/main.exe export --no-axioms \
    "examples/verified_access/$m.lean" > "_build/$m.ndjson" || exit 1
  "$SLEAN/target/release/slean-kcheck" check "_build/$m.ndjson" -j 8 || exit 1
done
```

Kernel replay alone does not perform the module audit. NDJSON also
omits record field metadata. For `Access.Request`, recover the ordered
labels `role`, `locked` from elaboration metadata or a reviewed schema
and validate the constructor, arity and field types against the checked
declarations. Never guess record labels from erased binder names.
A stock import of all of Init can bring extra axioms into the environment.
Keep the same prelude for whole-environment comparisons. Report an input
mismatch instead of weakening the axiom policy.

## Implement the build in this order

Use separate abstract types for the outputs of checking, auditing and
lowering. Keep their constructors private to the stage that enforces
their invariants. Each stage reads the same frozen declaration store.

```text
source bundle + requested Lean names + trust policy
    → elaborate and kernel-check → CheckedEnv
    → audit statements, dependencies and bounds → AuditedModule
    → derive public schemas and lower executable roots → LibraryPlan
    → emit private code, conversions and public API → host library
```

**Kernel.** In the slean tree, start with `crates/slean-kernel/src/lib.rs`
(`check_export` for a complete export), `crates/slean-term/src/decl.rs`
(`ConstantInfo`) and `crates/slean-kcheck` for loading examples.
Index every member of an inductive block. Resolve names in that store,
never by comparing numeric IDs from different stores. A rejected,
declined, incomplete or resource-exhausted check cannot produce a
checked module. With lazy proofs, load the proof values for the audit
or collect their dependency edges while checking. An absent body is
not an empty set of dependencies. Keep executable IR disabled during
proof checking. Runtime externs must have an explicit implementation
when compiled. Never execute a logical fallback body for an extern.

**Contract.** Port [Module_contract](https://github.com/querygraph/leanox/blob/verified-modules/lib/module_contract.ml) and
[Env.dependencies](https://github.com/querygraph/leanox/blob/verified-modules/lib/env.ml) before writing an emitter. Require a
nonempty list of distinct exports and at least one ordinary proof or
bound. Resolve every required name to a theorem. Use two different
graph walks, both with a visited set.

```text
required = proofs ∪ bound_proofs
mentions = walk(⋃ refs(type(p)) for p in required,
                expand only definitions using refs(type) ∪ refs(value))
require exports ⊆ mentions

reachable = walk(exports ∪ required, expand all declaration dependencies)
used = { d in reachable | d is an axiom or the quotient rule Quot.sound }
require used ⊆ allowed
```

A walk includes its roots. Collect constants in applications, binder
domains and bodies, let types, values and bodies, and both the structure
name and subject of a projection. Literal naturals and strings reference
`Nat` and `String`. Traverse shared expression nodes once per walk.
Full dependencies include the declaration type, definition, opaque
or theorem value where applicable, and all recursor rule right-hand
sides. Follow the types of allowed axioms too. A predicate such as
`Writes` can connect a theorem to `bounds`. A call appearing only in a
proof term cannot establish coverage.

The empty allowlist is the default. `--allow-axiom NAME` grants a named
exception. Report the actual assumptions used. `--no-axioms` additionally
rejects any axiom in the checked environment and excludes an allowlist.
A portable build should pin the types and provenance of trusted names.
Never infer trust from the fact that both implementations accept a name.

**Machine integers.** For each `--int-bound`, inspect the checked theorem
type syntactically. Peel one or more `∀ x : Nat` binders. The conclusion
must be `Nat.le (f x₁ … xₙ) xᵢ`, where `f` is an export. With de Bruijn
indices the application arguments must be exactly `n-1,…,0` and the
right side one index smaller than `n`. Check the entry itself has only
Nat inputs and a Nat result. Reject hypotheses, swapped or repeated
variables, fixed values and transformed inputs. Narrow only that entry's
public arguments and result. Keep checked conversion in both directions.
The proof gives no bound on intermediate arithmetic.

## Generate a typed library

The portable interface is a schema derived from the checked Lean types.
Keep qualified Lean names as identities. Include the order of all binders,
erased type slots, constructor names and order, field labels and order,
type arguments, recursion groups and bound argument positions. Host symbol
spelling, pointer layout, reference counts, allocation and scheduling
are private. Two namespaces can have the same final component. Reject
colliding host names before emitting files.

### Schema and conversions

[Entry_schema](https://github.com/querygraph/leanox/blob/verified-modules/lib/entry_schema.ml) opens the function telescope with
fresh locals and reduces each type to weak head normal form. Distinguish
a type binder from a value argument. Keep type binders in the internal
argument sequence and omit them from the host value arguments. A
reference to an earlier type parameter is its position, independent of
the binder's spelling. Derive the result schema too. A program that can
print a result might still lack a typed library conversion for it.

| Lean | LeanOx public type | Suggested safe Rust type | Shared observation |
|---|---|---|---|
| `Nat` | `Z.t` | arbitrary-precision unsigned integer | Exact nonnegative value |
| Bounded Nat entry | `int` | checked nonnegative integer wrapper | Same result for every input in the declared common range |
| `Bool`, `Char`, `String` | `bool`, `Uchar.t`, `string` | `bool`, `char`, `String` | Unicode scalar values and valid UTF-8, without normalization |
| `Prod α β` | `'a * 'b` | `(A, B)` | Positional equality |
| `Option α` | `'a option` | `Option<A>` | Distinguish absence from a present empty or zero value |
| `List α`, `Array α` | `'a list`, `'a array` | `Vec<A>` or distinct wrappers | Preserve order, duplicates and the Lean container kind in the schema |
| Structure, inductive | record, variant | struct, enum | Named constructor and ordered fields |
| Recursive family | recursive OCaml types | sized types using `Box` or shared handles | Same finite tree after forgetting physical sharing |
| Type variable | OCaml type variable | generic parameter or typed handle | Opaque payload is preserved |
| Nondependent function | typed closure | typed `Fn` with an appropriate lifetime | Same result on the same pure inputs |

For bounded integers, agree on a target profile. A 64-bit OCaml process
accepts `0..2^62-1` for a nonnegative `int`. Use this same maximum for
a matching Rust adapter, even if `usize` is wider. For a 32-bit OCaml
target use `0..2^30-1`. Reject negative inputs before evaluation, even
in unused fields. Preserve Lean Nat semantics including truncated
subtraction, `x / 0 = 0` and `x % 0 = x`. [Natural](https://github.com/querygraph/leanox/blob/verified-modules/lib/natural.ml)
enforces a numeral budget. Budget exhaustion is an execution failure,
never a wrapped answer or proof of inequality.

Reserve the names of a whole mutual family before descending into
fields. Check every member, including siblings absent from the entry
signature. Require nonempty constructor sets, no indices, only type
parameters, and uniform recursive applications to the same parameters
in order. Drop constructor parameters from runtime payloads. Distinguish
a record by checked structure metadata. Reject unsupported dependent
fields, inherited records, propositions, higher-kinded parameters and
dependent callbacks. See [mutual recursion](https://github.com/querygraph/leanox/blob/verified-modules/examples/Inductive.lean)
and [generic entries](https://github.com/querygraph/leanox/blob/verified-modules/test/data/Generic.lean).

Generate both directions from one schema. The law for a concrete codec
is `decode(encode(x)) = x` on valid inputs. Validate discriminants,
arity and nested values. Keep private runtime representations out of
public signatures. [Boundary_types](https://github.com/querygraph/leanox/blob/verified-modules/lib/boundary_types.ml),
[Binding_codegen](https://github.com/querygraph/leanox/blob/verified-modules/lib/binding_codegen.ml) and [the codecs](https://github.com/querygraph/leanox/blob/verified-modules/runtime/bindings.ml)
show how to share closed conversions across domains.

- For polymorphic calls, give each type parameter a fresh typed witness
  scoped to one invocation. Preserve distinct parameters even when the
  host types coincide. LeanOx uses a local extensible variant. Rust can
  use monomorphized typed code or scoped handles. If the Lean function
  duplicates a payload, share a handle rather than requiring arbitrary
  user-defined cloning. Test `duplicate` with an identity-bearing value.
- A type-only entry such as `absent` takes OCaml unit or an explicit Rust
  type argument. A returned closure must retain the converters it needs.
  A callback adapter decodes its input and encodes its result. Reverse
  those directions for a closure returned by Lean. Check `compose`
  after the originating call has returned and `foldPair` with a
  noncommutative step. Exceptions and panics are host failures. The
  proofs assume total, pure functions and cannot justify effects or
  dependence on callback counts.

### Lowering and publication

Use the audited exports as executable roots. [Lower](https://github.com/querygraph/leanox/blob/verified-modules/lib/lower.ml)
tracks reachable runtime definitions, erases proofs and type arguments,
and distinguishes code, constructors, eliminators and primitives.
[Codegen](https://github.com/querygraph/leanox/blob/verified-modules/lib/codegen.ml) handles saturated applications directly and
builds closures for partial applications. Preserve binder order,
constructor parameter erasure, projection positions and the selected
recursor rule. Evaluate only the chosen branch. Reject an executable
dependency on an axiom, even when the trust policy permits it in a proof.

For Rust, start with the first-order fragment needed by `grant`.
Generate a private implementation and a typed public wrapper from the
checked term. Add records, matches and recursive functions for `Access`.
Reuse slean's compiler machinery where it preserves these semantics.
Its `slean-compiler-ir` C emission alone does not provide a safe Rust
API or the contract checks. Keep compiler-specific IR out of the shared
module format.

A possible generated surface for two entries is

```rust
pub struct Request { pub role: Role, pub locked: bool }
pub enum Role { Reader, Editor }
pub enum Decision { Denied, Granted(Request, Nat) }

// Signatures only. Nat is arbitrary precision and MachineNat has a
// checked constructor for the agreed nonnegative range.
pub trait Policies {
    fn grant(request: MachineNat, limit: MachineNat) -> MachineNat;
    fn review(request: Request, ticket: Nat) -> Decision;
}
```

Free functions work equally well. Do not hand-code the policy in the
wrapper. Both clients should import generated modules like ordinary
libraries. Compare [the OCaml calls](https://github.com/querygraph/leanox/blob/verified-modules/examples/verified_access/client.ml).

Dune declares the generated `.ml` and `.mli` as targets of one rule.
[Compiler.write](https://github.com/querygraph/leanox/blob/verified-modules/bin/compiler.ml) stages files and renames each after
generation. A proof failure preserves the old pair. The two renames
do not provide crash-atomic publication. For Cargo, have a build tool
write a private module under `OUT_DIR` and include it from the crate.
Track source imports, toolchain, prelude, generator, public names,
proofs, allowlist and target profile as build inputs. On failure stop
the build. Never silently link a previous success. For multi-file
publication use a staged version directory and one published pointer.

## Conformance tests for a second implementation

### Run identical calls

Read [parity.jsonl](../examples/verified_access/parity.jsonl) as UTF-8.
Each line is one JSON array `[qualifiedEntry, arguments, expected]`.
This is a test format for these six entries. It is independent of the
LeanOx program driver and does not require JSON in a deployed library.

```json
["grant",["12","8"],"8"]
["Access.review",[["editor",false],"0"],["granted",["editor",false],"0"]]
["Access.approvedTicket",[["reader",false],["some","1"]],["none"]]
```

- Natural numbers are canonical unsigned decimal strings, including
  `"0"`. Never round-trip them through a floating-point JSON number.
- A request is `[role, locked]`, where role is `"reader"` or `"editor"`
  and locked is a JSON boolean. The schema fixes the field order.
- A variant is `[tag, ...payload]` with the exact Lean constructor leaf
  and arity. This includes `["none"]`, `["some", n]`, `["denied"]`,
  `["granted", request, n]`, `["single", request]` and `["both", left, right]`.
  Resolve the tag within the expected type. Compare whole values.

[check_vectors.py](../examples/verified_access/check_vectors.py) imports
the originals into stock Lean and checks every row as
`example : f args = expected := by rfl`. This works for these concrete
examples. Other modules may need lemmas or an explicit observation
function. Run each host adapter through [compare.py](compare.py).

```sh
python3 -B vermod/compare.py examples/verified_access/parity.jsonl ./host-adapter
```

The adapter reads one UTF-8 JSON array `[qualifiedEntry, arguments]` per
line from stdin and writes one JSON result per line to stdout in order.
Send diagnostics to stderr and exit nonzero on error. The runner withholds
the expected result and rejects missing, extra or different observations.
The adapter checks arity, field order, constructors and natural numbers
before calling the typed public API. See the [OCaml adapter](https://github.com/querygraph/leanox/blob/verified-modules/examples/verified_access/parity.ml).
Do not feed these examples into production code generation.

### Exercise rejection and parallel execution

Use the shared [negative inputs](rejections) and port the checks in
[verified_module.sh](https://github.com/querygraph/leanox/blob/verified-modules/test/verified_module.sh). In Rules, accept viaPredicate
and bound separately. Reject missing, first as a theorem, unrelated,
proofOnly, untrusted, partialBound, swappedBound and assumedBound. Change
the first definition to return y and require the old bound to fail. In
each other file request the only export with its equality theorem and
require schema rejection. Keep diagnostics backend-specific.
Run each mutation against both builders. Compare the failure category
and offending Lean name, independent of wording. Check exit status and
preservation of the last good output. An unsupported feature is not a
successful rejection of a bad proof. Require the corresponding good
build first.

| Change | Expected observation |
|---|---|
| Replace the body of `first` with its second argument | Kernel rejects the old proof. |
| Supply a definition instead of a theorem, omit an export from all statements or mention it only in the proof | Contract fails. A mention through a defined predicate succeeds. |
| Introduce a forbidden axiom through an intermediate theorem | Report the reachable assumption. |
| Partially apply the entry, swap arguments or add a premise to an integer bound | Bound recognition fails. |
| Hide an indexed sibling or value parameter inside a public inductive | Schema generation fails. |
| Pass a negative Nat, invalid UTF-8 or an out-of-profile machine integer | Reject at the host boundary. When the type forbids construction, test its checked parser. |

Repeat builds with one and eight workers. Compare each backend's own
generated sources for determinism. Simultaneously call the same closed
entry with independent inputs and test concurrent generic instantiations
with distinct payloads. A Rust `Send` or `Sync` requirement belongs on
the parallel wrapper where needed. Never grant it to arbitrary callbacks.

### Compare complete applications

A module proves a pure rule. Two applications can use it incorrectly
in different ways. Choose a shared Lean model with initial state,
input, output, transition and invariant. For each host define a
projection from its concrete state to this model. For every supported
input `x`, the intended refinement law is

```text
if step_host(h, x) = (h', y) and Inv(project(h))
then step_Lean(project(h), encode(x)) = (project(h'), encode(y))
 and Inv(project(h')).
```

Require initial-state agreement too. Model rejected inputs and their
effect on state. For nondeterministic algorithms compare membership in
a specified relation or a permitted sequential history. The projections
and the connection to native execution need separate justification.
Running the law on traces gives differential evidence. To claim a proof
of agreement for two pure algorithms, define both in the shared Lean
bundle and require refinement theorems to the same model, or prove
pointwise equality. A theorem about a Lean model alone cannot certify
a handwritten Rust or OCaml replacement.

| Shared abstraction | Laws worth requiring in Lean | Cross-host comparison |
|---|---|---|
| Permissions and quotas | Denial precedence, preservation of payloads, exact clamp, monotonicity | All role/lock pairs, absent and zero tickets, limits and large numbers |
| Parser and encoder | Decode after encode, canonicalization idempotence, rejection of malformed inputs | Same bytes, parsed values and error positions. Compare canonical encodings only when specified. |
| Map, set or cache | Lookup after insert or erase, other keys unchanged, cache transparency | Replay identical operations and compare lookups. Ignore bucket order. Include collisions and eviction. |
| Binder traversal | Capture avoidance, identity substitution, lifting and composition | Compare de Bruijn terms at every depth, including a shared child under different binders. Choose structural or alpha equality explicitly. |
| Dependency graph | Closure contains roots, is closed and minimal, distributes over root unions | Compare reachable names and dependency constraints. Allow different valid topological orders. See [Closure.lean](https://github.com/querygraph/leanox/blob/verified-modules/proofs/Closure.lean). |
| Parallel map or reduction | Unique ownership, coverage, order of gathering, associative combine and identity | Compare serial and parallel outputs by index. Require commutativity only if work can be reordered. |
| Stateful service | Invariant preserved by each successful step, specified failure behavior, idempotent retry where promised | Replay the same command log from the same snapshot and compare replies and projected state after every step. |

For example, in [the scheduler](https://github.com/querygraph/leanox/blob/verified-modules/examples/verified_scheduler/demo.ml)
both clients must reject zero grain, enumerate exactly `0 ≤ k < chunks n g`,
obtain half-open ranges from `bounds` and store each output at its logical
index. With `n = 10` and `g = 4`, compare `[(0,4),(4,8),(8,10)]` and
sums `[10,26,19]`, not just the total 55. Try an empty array, one item,
a final partial chunk, more workers than chunks and a grain larger than
the input. The partition proofs assume positive grain. They cannot
establish that a native worker ran, ran only once, synchronized its
writes or handled cancellation correctly.

## What to exchange between builds

For a joint deployment, use one versioned request consumed by both
build systems. The [requests](requests) are the v1 inputs. Adapters translate
these to their own build system. Here is the quota request.

```json
{
  "version": 1,
  "source": "examples/verified_access/Quota.lean",
  "toolchain": "leanprover/lean4:v4.36.0",
  "exports": ["grant"],
  "proofs": ["withinLimit", "overLimit"],
  "intBounds": ["bounded"],
  "policy": {"noAxioms": true, "allow": []},
  "machineNatMax": "4611686018427387903"
}
```

Resolve paths against the shared source root. Reject unknown versions,
missing inputs and inconsistent policies. Produce a separate report for
each build containing the request, SHA-256 digests of the transitive
inputs, checker and generator revisions, public schemas, bound positions,
actual assumptions, required theorem statements and per-case outcomes.
Keep timing and memory measurements outside semantic equality.

For independent elaborations compare resolved names and typed terms.
Normalize binder names to indices, universe parameters by declaration
position and references to fully qualified structured names. Preserve
binder kinds, universe applications, literal values, projection indices
and field order. Preserve DAG sharing internally but ignore allocation
IDs when comparing. Resolve unexpected differences by kernel comparison
in a common environment or a checked equivalence theorem. Matching
names or pretty-printed text alone is insufficient.

A useful first Rust milestone is a checked `grant` with all bound
mutations passing. Next implement all five Access exports and run every
shared row. Then add the scheduler, mutual and generic data, and finally
callbacks. Report support by feature until each stage passes its positive,
negative and parallel tests. Record any difference in trusted inputs
before comparing execution speed.
