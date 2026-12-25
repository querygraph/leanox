# 6. Large libraries

The café has two declarations of its own. Mathlib, the big library of mathematics for Lean, has hundreds of thousands. A second opinion on that is only useful if it arrives before you've lost interest.

## More cores

Lean itself is written in Lean, so the toolchain that you installed has a large library in it. We checked it with one core, then two, four and eight:

| Workers | Time | Compared with one |
|---:|---:|---:|
| 1 | 9.6 s | 1 |
| 2 | 5.7 s | 1.7 times as fast |
| 4 | 3.3 s | 2.9 times as fast |
| 8 | 2.3 s | 4.2 times as fast |

That's 224,592 declarations, the middle one of three runs, with the cache off. Loading the files took about 0.9 s every time, so the checking alone went from 8.7 s to 1.5 s.

Try it. `-j` sets the number of workers, and without it LeanOx uses all your cores:

```console
$ leanox check -j 8 "$(lean --print-prefix)/lib/lean/Lean.olean"
224592 declarations, 0 errors, 4 axioms, 3200 inductives/quotients
load 0.8363s  kernel 1.6374s  total 2.4737s  max domains 8
```

## Mathlib

If you have a copy of Mathlib with its compiled files, run this in its folder:

```sh
lake env leanox check -j 8 Mathlib
```

On the same Mac, with Mathlib for Lean 4.38.0-rc1, it took 25.2, 20.9 and 22.8 s in three runs with the cache off, and said:

```text
845099 declarations, 0 errors, 4 axioms, 7587 inductives/quotients
```

A Mac that is also somebody's desk gives you numbers like these. Take them as “about twenty seconds”, not as a race result.

## The cache

The first check of a library ends with a line that we've left out so far:

```text
writing the cache in the background for the next check
```

LeanOx has to turn Lean's files into its own form. It keeps the result, and the next check of the same files starts sooner: Lean's library loaded in 0.15 s, not 0.9.

The cache holds *terms*, not verdicts. Every proof is checked again each time. It belongs to exactly those files and that copy of LeanOx, and when a file changes, it's read again.

On a build server, nothing may go on in the background after the command ends. There you can write the cache first and wait for it:

```sh
lake env leanox cache Cafe
```

To do without one, set `LEANOX_CACHE=off`. That's how we ran the commands in this guide.

## Only your own part

If you've already checked a library, you may not want to check it again with every change of your own. Say so:

```console
$ lake env leanox check --trust-dependencies Cafe
TRUSTED, NOT CHECKED: 69422 declarations of 678 modules
  ~/.elan/toolchains/leanprover--lean4---v4.37.0/lib/lean: Init (678 modules, 69422 declarations)
4 of 69426 declarations checked, 0 errors, 4 axioms, 618 inductives/quotients
load 0.2579s  kernel 0.0124s  total 0.2702s  max domains 10
```

Now LeanOx checked four declarations, the café's two and two helpers that Lean made for them. It printed in capitals what it didn't check. That report is part of the answer. When you pass a result on to somebody, pass that line on with it.

Next: [in a script or CI](7-ci.md).
