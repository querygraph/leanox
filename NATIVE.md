# LeanOx native frontend

The native frontend translates Lean source into ordinary kernel declarations
in OxCaml. It is developed on `native-frontend`. Lean 4.37.0 is the
compatibility target. Stock Lean and the compiled frontend supply independent
comparisons. The native frontend still covers a subset of Lean and Mathlib.

## From source to checked declarations

1. [Project](lib/project.ml) resolves local sources and binary imports under
   the project root and include directories. It discovers independent files
   in parallel and records a deterministic dependency order. Imported .olean
   files supply existing declarations and frontend metadata.
2. [Lexer](lib/lexer.mll) and [Parser](lib/parser.ml) produce the native syntax
   tree. The parser splits source into command spans that domains can parse
   independently. It preserves scope, visibility, and the source information
   needed for diagnostics and generated declaration names.
3. [Scope](lib/scope.ml) resolves names, imports and namespace directives.
   [Native](lib/native.ml) schedules elaboration using declaration dependencies
   and computes types and terms. [Application](lib/application.ml),
   [Constraints](lib/constraints.ml), and [Synth_instance](lib/synth_instance.ml)
   handle argument inference, unification constraints and instance search.
   Each elaboration worker has private mutable state. Workers share immutable
   declarations. A coordinator publishes results in deterministic order.
4. [Matcher](lib/matcher.ml), [Equation](lib/equation.ml), and the constructor
   helpers translate source patterns and generated declarations into terms.
   The matcher uses structure metadata to assign named fields to constructor
   positions. An omitted field requires a trailing `..` marker.
5. The kernel independently checks declarations before binary publication.
   Tactics supply proof terms through ordinary elaboration and introduce no
   kernel rules. The compiled IR runtime is separate from native proof checking.

`leanox native` checks a project. `leanox build` checks it and writes modules.
`leanox build --oracle` also asks stock Lean to replay the generated
declarations. [Incremental](lib/incremental.ml) reuses previous parsing and
checking across edits. Reuse depends on source text, available tactic syntax,
and the dependencies read during elaboration.

## Adding native tactics

[Tactic_syntax](lib/tactic_syntax.ml) associates syntax with the Lean or Mathlib
module that provides it. The project loader resolves registered extensions
from source and binary import headers when a file contains a registered
extension keyword. Direct imports and public forwarding imports make the
syntax visible. A private forwarding import hides it. Changes to the
resulting catalogue invalidate the cached parse of an otherwise unchanged
file.

Lean's `exists` and Mathlib's `use` use the same witness and goal construction
through the native `refine` implementation. They select different default
dischargers. The current native `use` covers plain witness lists, a following
tactic for an open goal, and the explicit discharger forms on the paused
branch. A supplied tactic is tried on the remaining proposition.
`discharger := skip` leaves the goal for the enclosing script. The custom
discharger work has a native smoke test and a separate Mathlib comparison
recorded in [HANDOFF.md](HANDOFF.md). The expanded comparison stopped on
`keepDataGoal`. Both frontends accepted it, but the emitted definition
body or metadata differed.

Add a tactic in supported increments. Keep its grammar and import visibility
at the syntax boundary. Reuse existing elaboration and proof construction
when the upstream tactic's semantics permit it. Check accepted and rejected
examples with stock Lean and LeanOx, and replay the emitted proofs independently.
[test/native_use.py](test/native_use.py) also compares theorem statements by
name after replay. Strict module comparisons still require matching
declaration order and bodies. Further `use` forms and scoped instances
remain open.

## Lean version boundaries

[lean-toolchain](lean-toolchain) pins the release.
[tools/refresh_prelude.py](tools/refresh_prelude.py) regenerates the trusted
prelude, primitives, iterator fragments, binder data and instance metadata.
The build derives the supported binary version and commit from the pin and
the trusted exports. The reader checks them before decoding compacted
objects.

[Compact](lib/compact.ml) and [Compact_write](lib/compact_write.ml) own the
v4 region layout. [Olean_encode](lib/olean_encode.ml) owns expression and
level metadata. [Const_trie](lib/const_trie.ml) writes the declaration and
extra-name tries, and [Instance_summary](lib/instance_summary.ml) writes
the instance summaries used by stock Lean. These are serialization
boundaries. Native elaboration and tactics operate on checked terms and
environment entries.

## Verification and branch status

The verified 4.37 baseline matched 2,484 installed module headers and checked
224,592 declarations from Lean.olean with zero errors at eight domains. The
binary round-trip suite and all 230 facade modules passed. The stock source
suite still has gaps involving scoped instances, structure inheritance and
append inference. [HANDOFF.md](HANDOFF.md) gives the precise checkpoint,
test outcomes and benchmark limitations. [ARCHITECTURE.md](ARCHITECTURE.md)
covers shared kernel, storage and runtime design.

The native port is paused while the `line-by-line` branch explores direct
translation of Lean's own source into OxCaml. That experiment has a separate
worktree and starts from the verified 4.37 checkpoint.
