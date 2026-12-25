# 3. What you take on trust

A proof can be correct and still leave you with nothing, if it rests on something that nobody proved. Here are four theorems. Which of them would you accept?

```lean Axioms.lean
theorem todo : 7 * 6 = 42 := by sorry

theorem quick : 123457 % 7 = 5 := by native_decide

theorem slow : 123457 % 7 = 5 := by decide

theorem either (p : Prop) : p ∨ ¬p := Classical.em p
```

```console
$ lake build Axioms
warning: Axioms.lean:1:8: declaration uses `sorry`
Build completed successfully (5 jobs).
$ lake env leanox check Axioms
69427 declarations, 0 errors, 5 axioms, 618 inductives/quotients
load 0.2923s  kernel 0.8126s  total 1.1049s  max domains 10
```

LeanOx reports no errors, and one of these theorems has no proof at all.

This isn't an oversight. When you write `sorry`, Lean puts an axiom in its place, by the name of `sorryAx`, which proves anything. A checker checks that each step follows from what came before. An axiom is where you told it to start. **“0 errors” doesn't mean “no `sorry`”.**

## Ask about one theorem

The count of axioms for a whole module isn't much help either. Lean's library declares a few axioms, `sorryAx` among them, and they count whether or not you use them. So name the theorem, and add `--no-axioms`. LeanOx then refuses it if it rests on any axiom, and says which.

```console
$ lake env leanox check --no-axioms Axioms todo
disallowed axiom sorryAx
368 declarations, 0 errors, 1 axioms, 40 inductives/quotients
load 0.0915s  kernel 0.0145s  total 0.1060s  max domains 10
$ echo "exit status $?"
exit status 1
```

There is the missing proof. Now the two that find the remainder of 123457:

```console
$ lake env leanox check --no-axioms Axioms quick
disallowed axiom quick._native.native_decide.ax_1_1
212 declarations, 0 errors, 1 axioms, 21 inductives/quotients
load 0.0884s  kernel 0.0208s  total 0.1092s  max domains 10
$ lake env leanox check --no-axioms Axioms slow
212 declarations, 0 errors, 0 axioms, 21 inductives/quotients
load 0.0854s  kernel 0.0247s  total 0.1101s  max domains 10
```

`quick` and `slow` say the same thing. `decide` has the kernel work out the answer, so LeanOx worked it out again. `native_decide` compiles a small program, runs it, and records its answer as an axiom. If you accept `quick`, you trust Lean's compiler as well as its kernel. LeanOx can't tell you whether that answer is right. It can tell you that it was asked to believe it.

## The usual three

```console
$ lake env leanox check --no-axioms Axioms either
disallowed axiom Classical.choice
disallowed axiom propext
disallowed axiom Quot.sound
128 declarations, 0 errors, 3 axioms, 16 inductives/quotients
load 0.0763s  kernel 0.0064s  total 0.0828s  max domains 10
```

Every statement is true or false: that's ordinary mathematics, and Lean gets it from three axioms.

- `propext`: two statements that imply each other are equal.
- `Quot.sound`: related elements become equal when you divide by the relation.
- `Classical.choice`: you can pick an element from any type that has one.

Most of Mathlib rests on these three, and mathematicians accept them. So `--no-axioms` is stricter than most people want. Even our café needs them, because `simp` and `omega` do:

```console
$ lake env leanox check --no-axioms Cafe total_append
disallowed axiom propext
disallowed axiom Classical.choice
disallowed axiom Quot.sound
1491 declarations, 0 errors, 3 axioms, 78 inductives/quotients
load 0.1418s  kernel 0.0271s  total 0.1688s  max domains 10
```

Read the list. If it has only those three names, the theorem stands where most of mathematics does. If it has `sorryAx`, something is unfinished. If it has a name you don't know, somebody added an axiom, and you'll want to read what it says. [Chapter 7](7-ci.md) has a script that reads the list for you.

## What the checker can't see

Look at `total_append` once more. LeanOx has checked that the proof proves the statement. Nobody has checked that the statement is about a café. If `total` had left out the last order, the theorem might still hold, and the till would still be wrong.

That part of the work can't be handed to a kernel, or to two of them. Read the definitions and the statement. You don't have to read the proof.

Next: [take a proof apart](4-exports.md).
