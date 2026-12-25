# 1. Your first check

A café adds up its orders. Somebody claims that you can add up the morning, add up the afternoon, and add the two totals. It's true, and Lean can prove it. In this chapter you prove it once and check it twice.

## Install LeanOx

You need one of these:

- a Mac with Apple silicon
- Linux on x86-64 or ARM, with glibc 2.35 or later, such as Ubuntu 22.04

You also need GMP, a library for large numbers: `brew install gmp` on a Mac, or `apt install libgmp10` on Ubuntu. Then, in a new folder:

```sh
pkg=leanox-0.3.3-macos-arm64
base=https://github.com/querygraph/leanox/releases/download/v0.3.3
curl -fLO "$base/$pkg.tar.gz" -O "$base/$pkg.sha256"
shasum -a 256 --ignore-missing -c "$pkg.sha256"
tar -xzf "$pkg.tar.gz"
export PATH="$PWD/$pkg/bin:$PATH"
```

On Linux the package is `leanox-0.3.3-linux-x86_64` or `leanox-0.3.3-linux-aarch64`, and you use `sha256sum` in place of `shasum -a 256`. The guide's commands name the Mac's folder, so change that too. Look for the word `OK`: it means that the file arrived as it was published. It doesn't tell you who published it. The `export` line lasts until you close the terminal.

The package has a small example with it, which needs no Lean:

```console
$ leanox check --no-axioms leanox-0.3.3-macos-arm64/test/data/demo.ndjson
96 declarations, 0 errors, 0 axioms, 10 inductives/quotients
load 0.0019s  kernel 0.0042s  total 0.0061s  max domains 10
```

If you see `0 errors`, LeanOx works.

## Make the project

For the rest you need Lean, which you get with [elan](https://github.com/leanprover/elan). Make a folder `cafe` beside the package, and put three files in it. The first says which Lean to use:

```console
$ mkdir cafe
$ cd cafe
```

```text lean-toolchain
leanprover/lean4:v4.37.0
```

The second lists the modules that we'll write. Only one exists so far, and Lean doesn't mind.

```toml lakefile.toml
name = "cafe"
defaultTargets = ["Cafe"]

[[lean_lib]]
name = "Cafe"

[[lean_lib]]
name = "Shortcut"

[[lean_lib]]
name = "Axioms"

[[lean_lib]]
name = "Menu"
```

The third is the café:

```lean Cafe.lean
def total (orders : List Nat) : Nat :=
  orders.foldr (· + ·) 0

theorem total_append (a b : List Nat) :
    total (a ++ b) = total a + total b := by
  induction a with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.cons_append, List.foldr_cons] at *
    omega
```

Now compile it:

```console
$ lake build
Build completed successfully (5 jobs).
```

Lean has now checked the proof. It wrote what it checked to `Cafe.olean`, a file of definitions, statements and proofs in their full form, with nothing left of `simp` or `omega`.

## Check it again

```console
$ lake env leanox check Cafe
69426 declarations, 0 errors, 4 axioms, 618 inductives/quotients
load 0.2488s  kernel 0.6040s  total 0.8528s  max domains 10
```

`lake env` tells LeanOx where the project's compiled files are. The first time, you'll also see a line about writing a cache. [Chapter 6](6-large-libraries.md) explains it, and we leave it out until then.

The file has two declarations that you wrote. Where do the others come from? `Cafe` imports Lean's basic library, `Init`, without saying so, and your theorem rests on it. LeanOx takes nothing from there on trust. It checked every definition and every proof that `Cafe` imports, and yours last.

Here is what the lines say:

- **declarations**: definitions, theorems and types, each checked
- **errors**: how many failed. A failure also gets a line of its own, with the name.
- **axioms**: statements that were taken without proof. [Chapter 3](3-trust.md) is about them.
- **inductives/quotients**: the declarations of data types, such as `Nat` and `List`
- **load** and **kernel**: the time to read the files, and the time to check them

The command's exit status is 0 if every declaration passed. A script can rely on that.

## Check one theorem

You can name what you care about, after the module:

```console
$ lake env leanox check Cafe total_append
1491 declarations, 0 errors, 3 axioms, 78 inductives/quotients
load 0.1513s  kernel 0.0242s  total 0.1755s  max domains 10
```

Now LeanOx checks the theorem and only what it rests on, directly or not. That is still a good deal: lists, numbers, and what `simp` and `omega` used on the way.

Ask for something that isn't there, and you hear about it:

```console
$ lake env leanox check Cafe total_apend
leanox: unknown olean declaration total_apend
$ echo "exit status $?"
exit status 2
```

Status 2 means that LeanOx couldn't do what you asked. Status 1 means that it could, and found something wrong. We'll need something wrong for that.

Next: [a proof that isn't one](2-not-a-proof.md).
