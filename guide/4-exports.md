# 4. Take a proof apart

A compiled proof isn't magic. In this chapter you open one, change a single character, and see what LeanOx makes of it.

Take the smallest item on the menu:

```lean Menu.lean
theorem two_plus_two : 2 + 2 = 4 := rfl
```

`rfl` says: work out both sides, and they're the same.

## Write it as text

`Menu.olean` is a binary file. Lean 4.37.0 comes with `leanexport`, which writes a theorem and all that it rests on as text. We send it to a file:

```console
$ lake build Menu
Build completed successfully (5 jobs).
$ lake env leanexport Menu -- two_plus_two > menu.ndjson
$ wc -l menu.ndjson
     639 menu.ndjson
$ leanox check menu.ndjson
38 declarations, 0 errors, 0 axioms, 7 inductives/quotients
load 0.0012s  kernel 0.0040s  total 0.0052s  max domains 10
```

LeanOx needed neither the project nor Lean this time. The file has everything: 38 declarations, from equality to addition. You could send it to somebody else, and their checker could be a different one. Every checker in the [Lean Kernel Arena](https://arena.lean-lang.org) reads this format.

## Read it

Each line is one small piece, with a number that later lines use. Here are the numerals:

```console
$ grep natVal menu.ndjson
{"ie":471,"natVal":"2"}
{"ie":479,"natVal":"4"}
```

`ie` is the number of an expression. So expression 471 is the numeral 2, and 479 is the numeral 4. The last line is the theorem:

```console
$ tail -1 menu.ndjson
{"thm":{"all":[113],"levelParams":[],"name":113,"type":483,"value":486}}
```

It has a name, a statement (`type`) and a proof (`value`), each given by its number. Expression 483 is `2 + 2 = 4`. Expression 486 is `rfl` with its arguments filled in. That's all there is to a proof: an expression whose type is the statement.

## Change one character

Make the 4 a 5. The proof stays as it was:

```console
$ sed 's/"natVal":"4"/"natVal":"5"/' menu.ndjson > five.ndjson
$ leanox check five.ndjson
five.ndjson (export line 639): two_plus_two: type mismatch for two_plus_two
38 declarations, 1 errors, 0 axioms, 7 inductives/quotients
load 0.0010s  kernel 0.0040s  total 0.0050s  max domains 10
$ echo "exit status $?"
exit status 1
```

LeanOx worked out `2 + 2`, compared it with 5, and refused. It names the theorem and the line of the file.

## Change it into something true

Now be more generous. Make every 2 a 3, and the 4 a 6:

```console
$ sed 's/"natVal":"2"/"natVal":"3"/; s/"natVal":"4"/"natVal":"6"/' menu.ndjson > six.ndjson
$ leanox check six.ndjson
38 declarations, 0 errors, 0 axioms, 7 inductives/quotients
load 0.0012s  kernel 0.0041s  total 0.0053s  max domains 10
```

It passes, and it should. The file now says that 3 + 3 = 6, and `rfl` proves that just as well. It still goes by the name `two_plus_two`. The name is a label, and LeanOx makes no judgment about labels.

This is worth remembering when somebody shows you a file that checks. The checker says that *this statement* has a proof. Which statement it is, you have to read for yourself.

## Break the file

What if the file isn't a proof at all? Take out a line in the middle:

```console
$ sed 300d menu.ndjson > torn.ndjson
$ leanox check torn.ndjson
leanox: line 300: undefined expression id 217
$ echo "exit status $?"
exit status 1
```

A later line asks for an expression that never came. LeanOx stops there, and says nothing about the theorem. The status is 1, as for a wrong proof: the file was refused. Status 2 is for a file that LeanOx can't judge, such as one in a format that it doesn't know. Version 0.3.2 gave 2 for both. So in a script, ask whether the status is 0, and treat all others as “not checked”.

Next: [when 0 is 1](5-arithmetic.md).
