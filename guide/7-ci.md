# 7. In a script or CI

You've read the list of axioms once. You won't do it every day. This script does, and fails when the list has something new.

```sh check.sh
#!/bin/sh
# check.sh MODULE THEOREM: check a module, and what a theorem rests on.
module=$1 theorem=$2

lake build "$module" || exit 1
lake env leanox check "$module" || exit 1

report=$(lake env leanox check --no-axioms "$module" "$theorem" 2>&1)
echo "$report" | grep -q ' 0 errors,' || { echo "$report"; exit 1; }
others=$(echo "$report" | sed -n 's/^disallowed axiom //p' |
  grep -vx -e propext -e Quot.sound -e Classical.choice)
if [ -n "$others" ]; then
  echo "$theorem rests on:" $others
  exit 1
fi
echo "$theorem holds, by the usual axioms at most"
```

It asks three questions. Does everything in the module check? Does the theorem? And does it rest on anything besides the usual three axioms?

```console
$ sh check.sh Cafe total_append
Build completed successfully (5 jobs).
69426 declarations, 0 errors, 4 axioms, 618 inductives/quotients
load 0.2627s  kernel 0.7715s  total 1.0342s  max domains 10
total_append holds, by the usual axioms at most
$ echo "exit status $?"
exit status 0
```

Now try it on what isn't finished:

```console
$ sh check.sh Axioms todo
warning: Axioms.lean:1:8: declaration uses `sorry`
Build completed successfully (5 jobs).
69427 declarations, 0 errors, 5 axioms, 618 inductives/quotients
load 0.2877s  kernel 0.6171s  total 0.9047s  max domains 10
todo rests on: sorryAx
$ echo "exit status $?"
exit status 1
```

And on the coffee:

```console
$ sh check.sh Shortcut price
Build completed successfully (5 jobs).
.lake/build/lib/lean/Shortcut.olean (environment position 215487): free_coffee: type mismatch for free_coffee
224594 declarations, 1 errors, 4 axioms, 3200 inductives/quotients
load 0.8249s  kernel 1.3390s  total 2.1638s  max domains 10
$ echo "exit status $?"
exit status 1
```

The first question caught that one. It has to come first, because naming a theorem checks only what the theorem rests on.

## Rules for the script

- **Pass only on status 0.** Status 1 means that something failed. Status 2 means that there's no verdict. A crash gives yet another number. None of them is a yes.
- **Name the theorems that matter.** A list of five in the script says more than “the library checks”. It also notices when somebody renames one.
- **Fix the version of LeanOx**, and check its checksum, as in [chapter 1](1-first-check.md). A checker that changes by itself is one more thing to trust.
- **Keep Lean's own check.** LeanOx is the second opinion.
- **Limit the cores on a shared machine**, with `-j 4`, or `LEANOX_MAX_DOMAINS=4` for every LeanOx that the script starts.

## Which Lean?

LeanOx 0.3.3 reads the compiled files of Lean 4.37.0 and 4.38.0-rc1. The format changes from release to release, and it refuses to guess. With another version you get status 2 and a line like this one:

```text
Init.olean: expected Lean 4.37.0 or 4.38.0-rc1 in Init.olean
```

An export, as in [chapter 4](4-exports.md), may also come from Lean 4.34.1, 4.35.0 or 4.36.0. If your project is on another release, this check has to wait until LeanOx knows it. Don't let the script skip it quietly.

Next: [how it works](8-inside.md).
