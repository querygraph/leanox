# 9. Trying to fool it

Who checks the checker? Nobody has proved LeanOx correct. What we can do is try to make it say yes when it should say no, and tell you what happened.

## How we try

- **Known traps.** The Lean Kernel Arena collects small files, some right and some wrong, many of them made from bugs that somebody once found in a checker. LeanOx's tests have about 400 of them inside.
- **Random questions.** A program makes up definitions, types and equations, some of them broken on purpose, and asks both Lean and LeanOx. We look at every answer that differs. The programs that make them up come from slean.
- **Real libraries.** Lean's own library and Mathlib have to pass, with no errors. This finds the opposite mistake, a checker that says no to good proofs.

## What we found

In LeanOx itself, during December 2026:

**It said yes when it should have said no.** Version 0.3.1 accepted some data types that Lean refuses, in which the type being defined is hidden inside another type's arguments. We know of no false statement that you could prove with it, but that's luck, not a defense. It's fixed in 0.3.2. If you have 0.3.1, replace it.

**It said no when it should have said yes.** Lean has a marker, `eagerReduce`, by which a proof tells the kernel to compute at once. LeanOx ignored it, and ran out of steps on correct proofs. That's fixed in 0.3.2 as well.

**It fell over.** Give 0.3.2 a proof that needs very deep recursion, and the program can crash. OxCaml reports a full stack in its own way, and our code was waiting for the usual one. A crash isn't a yes, so nothing false got through. Version 0.3.3 refuses that one declaration, says so, and goes on.

**It's still wrong here.** With Lean 4.37's rules, LeanOx refuses one kind of data type that Lean accepts, where a note in a constructor's result makes Lean treat the type differently. Random questions found it. Nothing in Lean's library or Mathlib is of that kind.

## The arena

LeanOx is in the [Lean Kernel Arena](https://arena.lean-lang.org), where checkers are compared in public on the same files. Of the 502 tests that count, it got all 502 right, and so did seven others of the 32 checkers there. Mathlib is the largest file. These are the six that finished it sooner, LeanOx, and Lean's own kernel:

| Checker | Mathlib | Right verdicts, of 502 |
| --- | ---: | ---: |
| aitp | 8.5 s | 502 |
| slean | 10.8 s | 495 |
| rpylean | 10.9 s | 469 |
| diesis | 15.0 s | 502 |
| gruszka | 18.7 s | 500 |
| soulgem | 19.5 s | 502 |
| **LeanOx** | **21.6 s** | **502** |
| Lean's own kernel | 649.2 s | 470 |

Those are the arena's own measurements on 25 December 2026, one run each, and the board changes. Where a checker has fewer than 502, it mostly declined to judge a file, and seldom judged it wrongly. Lean's own kernel declined 31 and ran out of time on one.

LeanOx is quick there because it uses eight cores. The arena ranks by the number of instructions, and by that count LeanOx is 17th of the 27 that got Mathlib right.

A perfect score means that nobody has written the file yet that we get wrong. If you can write it, please [send it to us](https://github.com/querygraph/leanox/issues).

## Before you rely on it

- Two kernels that agree are better than one. They can still share a mistake, all the more since LeanOx learned from Lean and slean.
- LeanOx reads what Lean wrote. If a file was changed between Lean and LeanOx, LeanOx checks the changed file.
- `0 errors` includes theorems that rest on `sorry`. Name your theorem, and read the list of axioms.
- A proved statement can still be the wrong statement.

The last one is the most common, and no checker will ever find it. That's what you're for.

# Quick reference

## Commands

| Command | What it does |
|---|---|
| `lake env leanox check Cafe` | Checks a module and everything it imports |
| `lake env leanox check Cafe total_append` | Checks one theorem and what it rests on |
| `leanox check menu.ndjson` | Checks an export |
| `lake env leanox cache Cafe` | Writes the cache and waits for it |
| `leanox --version` | Prints the version |

## Options of `check`

| Option | What it does |
|---|---|
| `-j N` | Uses at most N cores |
| `--no-axioms` | Refuses every axiom, and lists them |
| `--trust-dependencies` | Checks only your own library, and lists what it took on trust |
| `--fuel N` | Sets the limit of steps for each declaration |

## Exit status

| Status | Meaning |
|---|---|
| 0 | Everything passed, given the axioms |
| 1 | Something failed, an axiom was refused, or an export is damaged |
| 2 | No verdict: a missing file, or a format or version of Lean that LeanOx doesn't read |
| other | A crash, and no verdict |

## Settings

| Variable | What it does |
|---|---|
| `LEANOX_CACHE` | The folder of the cache, or `off` |
| `LEANOX_MAX_DOMAINS` | The most cores that any LeanOx may use |

## Links

- [LeanOx on GitHub](https://github.com/querygraph/leanox), with [all releases](https://github.com/querygraph/leanox/releases)
- [slean](https://github.com/vjeux/slean), Lean in Rust, from which much of LeanOx is adapted
- [The Lean Kernel Arena](https://arena.lean-lang.org)
- [Type Checking in Lean 4](https://ammkrn.github.io/type_checking_in_lean4/), a book by Chris Bailey about what a kernel has to do
- [Verified Modules in Lean, OCaml, and Rust](https://firstpair.org/read/vermod/), which compares slean, LeanOx, Rattle and Vox on one example
