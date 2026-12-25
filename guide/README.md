# The LeanOx Guide

Lean is a language in which you can prove things, and a machine checks the proof. LeanOx is a second machine. It reads what Lean has compiled and checks every proof again, with a kernel of its own, on all your cores.

This guide is for somebody who has written a little Lean, or has to decide whether to believe somebody who has. You need no OxCaml. The chapters follow one small project, a café with a price list, and each takes a few minutes:

1. [Your first check](1-first-check.md)
2. [A proof that isn't one](2-not-a-proof.md)
3. [What you take on trust](3-trust.md)
4. [Take a proof apart](4-exports.md)
5. [When 0 is 1](5-arithmetic.md)
6. [Large libraries](6-large-libraries.md)
7. [In a script or CI](7-ci.md)
8. [How it works](8-inside.md)
9. [Trying to fool it](9-fooling-it.md)

A line that starts with `$` is a command to type, and what follows is what it printed. We ran these with LeanOx 0.3.3 and Lean 4.37.0 on a Mac with an M1 Max and ten cores, on 24 December 2026. Your times will differ, and so will `max domains`, the number of cores that took part.

LeanOx is experimental. Nobody has proved it correct. Use it as a second opinion, beside Lean's own check and not in its place.
