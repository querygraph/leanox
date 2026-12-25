# 5. When 0 is 1

In Lean, a number is either zero or the number after another number. By that definition, a million is a million steps from zero, and adding is counting. A kernel that counted would never finish. So it cheats: when it sees `123457 % 7`, it uses the computer's own division.

Is that safe? It is if `%` means what everybody thinks. This chapter is about the case where it doesn't.

## An addition that forgets

The package has a file in which `Nat.add` has been changed. In Lean it would read:

```lean
def Nat.add (a b : Nat) : Nat := a
```

It's a perfectly good definition. It takes two numbers and gives back a number, and nothing is wrong with its type. It just isn't addition.

Now suppose that a checker uses the computer's addition for anything named `Nat.add`. Then it believes two things:

- `0 + 1 = 1`, because the computer says so.
- `0 + n = 0` for every `n`, because the definition says so: the answer is the first number.

Put 1 for `n` in the second, and you have `0 + 1 = 0`. Together with the first, `0 = 1`. From there you can prove anything, coffee included.

Each step is correct. The file really has these theorems, by the names `altered`, `zero_add` and `unsound`. Give it to LeanOx:

```console
$ leanox check ../leanox-0.3.2-macos-arm64/test/data/altered-add.ndjson
../leanox-0.3.2-macos-arm64/test/data/altered-add.ndjson (export line 128): Nat.add: primitive dependency Nat.add differs from the pinned Init (body)
17 declarations, 1 errors, 0 axioms, 4 inductives/quotients
load 0.0012s  kernel 0.0057s  total 0.0068s  max domains 10
$ echo "exit status $?"
exit status 1
```

LeanOx refuses the definition, not the theorems. Once `Nat.add` isn't addition, there's no point in going on about what follows from it.

## How it knows

LeanOx has a list of the operations that it computes itself. This is from its [source](https://github.com/querygraph/leanox/blob/v0.3.2/lib/primitive.ml):

```ocaml
let operations = [
  "Nat.add",("add",Number Kernel_nat.add);
  "Nat.sub",("sub",Number Kernel_nat.sub);
  "Nat.mul",("mul",Number Kernel_nat.mul);
  "Nat.div",("div",Number Natural.div);
  ...
```

For each name on the list, it also carries a copy of the definition from Lean's own library, with everything that this definition uses. Before it computes anything, it compares the file's definitions with the copies, piece by piece. Names of variables may differ. Nothing else may.

The comparison must not compute, or it would use the addition that it's there to examine.

## The price of being strict

A strict rule refuses honest people too. Lean's library changes from release to release. The 0.3.2 release has the definitions of Lean 4.37.0 and 4.38.0-rc1. When we tried it on projects made with Lean 4.34 and 4.36, it refused them: a few helper definitions had been rewritten since, and still computed the same.

There were two ways out. We could have allowed definitions that look close enough. Instead we added exact copies from the older releases, and kept the comparison as it was. That's in the source now, and will be in the next release.

We chose the version that says no too often. If a checker refuses a good proof, you lose an afternoon. If it accepts a bad one, you may not find out.

Next: [large libraries](6-large-libraries.md).
