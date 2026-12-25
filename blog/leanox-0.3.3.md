# LeanOx enters the Lean Kernel Arena, and gets every verdict right

![A red ox leaps over a city toward three figures on a rooftop](../cover/leanox-headboard.png)

*December 25, 2026 · LeanOx 0.3.3*

The [Lean Kernel Arena](https://arena.lean-lang.org) is where programs that check Lean proofs are compared in public. It gives them all the same files. Some hold correct proofs, up to the whole of Mathlib. Others hold a lie, and many of those were made from a bug that somebody once found in a real checker. A good checker says yes to the first kind and no to the second.

LeanOx joined this morning. Of the 502 tests that count, it got **502 right**. Eight of the 32 checkers on the board can say that today.

## How long does it take?

Mathlib is the largest file there, with 838,926 declarations. These are the six checkers that finished it sooner than LeanOx, then LeanOx, and then Lean's own kernel.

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

These are the arena's own measurements, one run each, as its board showed them on December 25, 2026. Where a checker has fewer than 502, it mostly declined to judge a file, and seldom judged it wrongly. Lean's own kernel declined 31 and ran out of time on one.

So LeanOx is seventh of the 27 checkers that got Mathlib right, and fourth of those that got everything right. It took a thirtieth of the time of Lean's own kernel, which works on one thread. LeanOx used eight.

The arena's own ranking tells another story, and we should tell it too. It counts instructions, which doesn't reward a program for using more cores. LeanOx needed 1,051 billion on Mathlib, aitp 238 billion, and the leanest checker, lojok, 54 billion. By that measure we're 17th of the 27. We finish early because eight cores are busy, not because we do little.

## Try it on your own project

You don't need the arena's files. LeanOx reads the compiled modules that a Lean build leaves on disk, follows their imports and checks every declaration with its own kernel.

```sh
cd ~/src/mathlib4
lake env leanox check -j 8 Mathlib
```

On an M1 Max that takes 21 to 25 seconds for Mathlib, built with Lean 4.38.0-rc1: 845,099 declarations, zero errors, four axioms. Lean's own library, 224,592 declarations, takes 9.6 seconds with one worker and 2.3 with eight.

[Download 0.3.3](https://github.com/querygraph/leanox/releases/tag/v0.3.3) for Apple Silicon or Linux, on x86-64 or ARM. [The LeanOx Guide](https://firstpair.org/read/leanox/) starts there. In its second chapter you prove that two and two make five, Lean builds it without a warning, and LeanOx refuses it.

## Why did 36 workers lose to 24?

Here is the measurement that bothered me most this month. On an 18-core Intel Mac, Mathlib took 18.5 seconds with 24 workers and 20.1 seconds with 36. More cores, more time.

The kernel was fine. It kept getting faster with every worker we gave it. The loading was getting slower.

So we asked each loading phase how much processor time it used, and how much of that was ours. One phase lays the decoded modules end to end in a single array. At 24 workers it took 1.6 seconds of wall time. Its own work came to 1.4 processor-seconds. The operating system spent another 13.5 on its behalf.

What was the system doing for 13.5 seconds? Our first guess was that many threads touching fresh pages of one large mapping must queue behind each other. A twenty-line C program said no. Twenty-four threads can touch two gigabytes of a single mapping in a fifth of a second.

The cause was how we had cut the work. Each worker took one module at a time, so 24 of them were touching small neighbouring pieces of the array. And as each finished a module it unmapped that module's buffer. An unmap makes every other thread's page faults wait.

The fix is two sentences long. Give each worker one contiguous run of modules. Release the buffers afterwards, on one thread.

| Laying out Mathlib's terms | 24 workers | 36 workers |
| --- | ---: | ---: |
| Before | 1.49 s | 1.88 s |
| After | 0.32 s | 0.63 s |

Decoding had the same habit with the files it had finished reading, and got the same cure. The whole run at 36 workers went from 20.1 seconds to 15.5, and 36 workers now beat 24.

## What Linux had to say

All of that was on macOS. Would Linux agree?

In a Linux virtual machine with 16 processors, decoding took 5.7 seconds at 16 workers, more than twice what it took on macOS, and barely moved between 8 and 16.

It turned out we had written one line for Linux alone. After decoding a module, a worker asked the system to drop that file's pages so they would not count against our memory. On macOS the call does nothing. On Linux it interrupts every processor.

We moved that call to the same place as the others: afterwards, on one thread. Decoding dropped from 5.7 seconds to 2.6.

Three changes, then, and one lesson. Don't change the memory map next to parallel work.

## What the tests caught

A perfect score is a statement about 502 files. We've been wrong before, and recently.

LeanOx 0.3.1 accepted some data types that Lean refuses. We don't know of a false statement that you could prove with one, but we were lucky there, not careful. We found it while we prepared for the arena, and 0.3.2 fixed it. Then 0.3.2 crashed on proofs that need very deep recursion. In 0.3.3 it refuses such a declaration by name and goes on with the rest.

One difference that we know of remains. With the rules of Lean 4.37, LeanOx refuses a rare kind of data type that Lean accepts. Neither Lean's library nor Mathlib has one.

The checker has no proof of its own correctness, and it is younger than Lean's kernel. Use it as a second opinion, and keep Lean's own check.

## What we'll work on

Of the 21 seconds on Mathlib in the arena, LeanOx spent eight on reading the file. The fastest checker had nearly finished everything by then. That's where we'd start, and the kernel's instruction count comes next.

If you know a file that LeanOx gets wrong, [we would like to see it](https://github.com/querygraph/leanox/issues). So would the arena, which [collects them](https://github.com/leanprover/lean-kernel-arena).
