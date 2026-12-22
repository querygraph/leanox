# LeanOx 0.2.0 checks all of Mathlib, and the cores that waited on the operating system

![A red ox leaps over a city toward three figures on a rooftop](../cover/leanox-headboard.png)

*December 21, 2026 · LeanOx 0.2.0*

A week ago our parallel checker could replay the Lean compiler's own library. Today it replays Mathlib.

LeanOx 0.2.0 reads the compiled modules that a Lean build leaves on disk, follows their imports and checks every declaration with its own kernel. For Mathlib that is **833,255 declarations**. The run finishes with zero errors and reports four axioms.

You point it at a project the way you would point `leanchecker` at one.

```sh
cd ~/src/mathlib4
lake env leanox check -j 8 Mathlib
```

There is no export step and no Lean process involved in the check. [Download 0.2.0](https://github.com/querygraph/leanox/releases/tag/v0.2.0) for Apple Silicon or Intel macOS, or build the source archive with OxCaml on Linux.

## How long does it take?

We compare with [slean](https://github.com/vjeux/slean), the Rust checker LeanOx started from. Both read the same installed files of Mathlib for Lean 4.37.0. LeanOx runs with its cache off and slean with cold proofs, so neither has seen the input before.

| Machine | Workers | LeanOx | slean |
| --- | ---: | ---: | ---: |
| 10-core Apple Silicon Mac | 8 | 17.5 s | 26.2 s |
| 18-core Intel Mac | 8 | 29.1 s | 37.9 s |
| 18-core Intel Mac | 16 | 18.2 s | 25.0 s |
| 18-core Intel Mac | 24 | 16.4 s | 22.5 s |
| 18-core Intel Mac | 36 | 15.0 s | 20.0 s |

These are medians of three interleaved runs. The Intel Mac was also running another build, so read its rows as approximate.

A second check of the same files is faster still. LeanOx keeps what it decoded in a cache file and maps it the next time, which brings Mathlib to about 12 seconds on the Apple Silicon Mac.

For a sense of scale, standard Lean's `leanchecker --fresh Lean` replays the compiler's library on one thread in 76 seconds on that Mac. LeanOx checks the same 224,592 declarations in 13.9 seconds with one worker and about 2.3 seconds with eight.

## Why did 36 workers lose to 24?

Here is the measurement that bothered me most this week. On the Intel Mac, Mathlib took 18.5 seconds with 24 workers and 20.1 seconds with 36. More cores, more time.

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

We built LeanOx and slean in a Linux virtual machine with 16 processors and ran the same check. LeanOx was ahead there too. But decoding took 5.7 seconds at 16 workers, more than twice what it took on macOS, and barely moved between 8 and 16.

It turned out we had written one line for Linux alone. After decoding a module, a worker asked the system to drop that file's pages so they would not count against our memory. On macOS the call does nothing. On Linux it interrupts every processor.

We moved that call to the same place as the others: afterwards, on one thread. Decoding dropped from 5.7 seconds to 2.6. The whole check of Mathlib at 16 workers went from 24.6 seconds to 21.7, against 35.2 for slean.

Three changes this week, then, and one lesson. Don't change the memory map next to parallel work.

## Where LeanOx is still behind

Lean can also write a library out as one large text file, and both checkers read that format. There slean wins. On Mathlib's 6.5 GB export it takes about 10 seconds on the Apple Silicon Mac and LeanOx about 18. Most of the difference is in reading the file, where LeanOx spends roughly four times the processor time. Its kernel is also slower than slean's on Apple Silicon, while on the Intel Mac it is faster.

Checking is also the small part of what Lean does. Elaborating Mathlib from source takes far longer than replaying it, and LeanOx 0.2.0 does not speed that up. Its own source frontend is experimental and does not build Mathlib.

And the checker has no proof of its own correctness. It is younger than Lean's kernel. Use trusted inputs and keep validating proofs with standard Lean.

## Try it

Install GMP with Homebrew, [download the release](https://github.com/querygraph/leanox/releases/tag/v0.2.0) and follow the [install notes](https://github.com/querygraph/leanox/blob/main/PREVIEW.md#install-on-macos). The bundled demo runs without Lean installed. With Lean 4.37.0 and a built project, `lake env leanox check -j 8 YourLibrary` checks it.

The [benchmarks](https://github.com/querygraph/leanox/blob/main/BENCHMARKS.md#checking-mathlib) describe how each number here was measured. If your library fails where standard Lean accepts it, or passes where it should not, [we would like to hear about it](https://github.com/querygraph/leanox/issues).
