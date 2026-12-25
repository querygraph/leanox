# 8. How it works

You don't need this chapter to use LeanOx. It's here because you're asked to trust a program, and you may want to know what it does.

## What a kernel does

A proof in Lean is an expression, and its type is what it proves. So checking a proof means finding the type of an expression and comparing it with the statement. The first part follows the shape of the expression, and is mostly bookkeeping.

The second part is where the work is. The type that you find is rarely written as the statement is. In `two_plus_two`, one side says `2 + 2` and the other says `4`. The kernel has to decide whether they come to the same, and for that it computes: it replaces names by their definitions and functions by their results, until it can tell. In a large library it does this many millions of times.

## Why many cores help

A theorem uses earlier theorems. That sounds as if you had to check them in order. You don't. To check a proof, you need the *statements* of the theorems it uses. Whether those have correct proofs is a separate question, and another core can answer it at the same time.

At the end all answers have to be yes. That's why chapter 2 had one error: `price` was fine, given `free_coffee`, and `free_coffee` was not.

One thing has to be ruled out: two theorems that prove each other. Every declaration has a place in the file, and a proof may use only what comes before it.

So LeanOx first reads all files into one table of expressions. If the same expression occurs a thousand times, the table has it once. Then the table is frozen. Nobody can change it any more, so all workers can read it without waiting for each other. Each worker takes the next declaration that nobody has taken, checks it, and comes back for more. What it works out on the way goes into a private table that only it can see.

## Never do it twice

Computing is slow, and the same question comes up again and again. LeanOx gives every value that it meets a number, and equal values get the same number. To ask whether two values are the same, it often has to compare only two numbers.

It also puts off what it may not need. Much of a proof is itself made of proofs, and which proof you have of a fact never matters. LeanOx checks those, but doesn't compute with them.

These ideas aren't ours. They come from the literature, from slean and from other checkers whose code we've read, and the source names them where it uses them.

## Why it gives up

Some computations would take longer than you have. LeanOx counts its steps, and has a limit for each declaration. When it gets there, it reports `kernel step budget exhausted` as an error of that declaration. The proof may be right. LeanOx didn't find out, and it won't guess.

`--fuel N` sets another limit. It can turn “I don't know” into an answer. It can't turn a no into a yes.

## Why OxCaml

OxCaml is Jane Street's extended OCaml. It lets a program run on several cores with one memory, which the frozen table needs. It also lets us lay out data tightly where speed matters, and write ordinary OCaml elsewhere. A checker is a program that people should be able to read, and most of LeanOx's kernel looks like the rules that it implements. [Why LeanOx?](https://github.com/querygraph/leanox/blob/main/Why-LeanOx.md) says more, and [the architecture notes](https://github.com/querygraph/leanox/blob/main/ARCHITECTURE.md) say everything.

Next: [trying to fool it](9-fooling-it.md).
