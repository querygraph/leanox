# 2. A proof that isn't one

The café wants its coffee free. This module says that two and two make five, and from there any bill can be argued down.

```lean Shortcut.lean
import Lean

-- Adds a "proof" of False without
-- asking Lean's kernel.
set_option debug.skipKernelTC true in
run_elab Lean.addDecl <| .thmDecl {
  name := `free_coffee, levelParams := []
  type := .const ``False []
  value := .const ``True.intro [] }

theorem price : 2 + 2 = 5 :=
  free_coffee.elim
```

`free_coffee` claims to prove `False`. Its proof is `True.intro`, which proves `True`. Lean's kernel would refuse it at once, but the option above it tells Lean not to ask the kernel. After that, `price` is an honest proof from a dishonest theorem.

```console
$ lake build Shortcut
Build completed successfully (5 jobs).
```

No error and no warning. Many people would now ask Lean what `price` rests on:

```lean Ask.lean
import Shortcut
#print axioms price
```

```console
$ lake env lean Ask.lean
'price' does not depend on any axioms
```

That's true as far as it goes. `free_coffee` isn't an axiom. It's a theorem whose proof is wrong, and `#print axioms` doesn't check proofs.

## Ask LeanOx

```console
$ lake env leanox check Shortcut
.lake/build/lib/lean/Shortcut.olean (environment position 215487): free_coffee: type mismatch for free_coffee
224594 declarations, 1 errors, 4 axioms, 3200 inductives/quotients
load 0.7849s  kernel 1.7080s  total 2.4929s  max domains 10
$ echo "exit status $?"
exit status 1
```

LeanOx read the compiled file. It never saw the option or the comment, only a theorem with a statement and a proof that don't fit.

There is one error, not two. `price` is a correct proof *if* `free_coffee` is a theorem, so it gets no complaint of its own. This is why a single error matters even if it's in a corner of the library that you never look at. Everything that rests on it is in doubt.

## Would Lean have noticed?

Yes, if asked. Lean comes with a tool that sends a compiled file through its kernel again:

```console
$ lake env leanchecker Shortcut 2>&1 | tail -3
  True
but it is expected to have type
  False
```

So you don't need LeanOx to catch *this* shortcut. What LeanOx adds is a different kernel. If Lean's kernel had a bug that let a false proof through, `leanchecker` would have the same bug, because it is the same kernel. A different program would have to be wrong in the same way.

How different is LeanOx? It's a separate program, in another language, and no part of Lean's kernel is linked into it. But it wasn't designed in isolation. Its code is adapted from [slean](https://github.com/vjeux/slean), a version of Lean in Rust, and from Lean itself. Programs that share a design can share a mistake, so count LeanOx as a second opinion from a colleague, not from a stranger.

## Who would do this?

Hardly anybody would do it on purpose. But Lean lets programs write proofs: tactics, plugins, and more and more often an AI that is rewarded when the build turns green. None of them has to be malicious to leave out a step. The compiled file is what they hand over in the end, and that is what LeanOx reads.

Next: [what you take on trust](3-trust.md).
