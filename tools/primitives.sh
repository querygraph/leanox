#!/bin/sh
set -eu
# Trusted declarations used to justify kernel literal reductions and
# the runtime data representations. Do not regenerate from user input.
# lib/primitives.ndjson is made with Lean 4.37.0 and no arguments,
# lib/primitives-4.38.ndjson with 4.38.0-rc1 and what its kernel adds:
#   ByteArray ByteArray.size 'ByteArray.getAsNat!' UInt8.ofNat
exec "$(lean --print-prefix)/bin/leanexport" Init -- \
  Nat Nat.add Nat.mul Nat.div Nat.sub Nat.mod Nat.gcd Nat.pow Nat.beq Nat.ble \
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Bool Char.ofNat List \
  String String.ofList Prod ite dite Decidable.decide Decidable.isTrue Decidable.isFalse instDecidableEqBool instDecidableEqNat \
  Nat.decEq Nat.decLe Nat.decLt instDecidableAnd instDecidableOr instDecidableNot \
  Bool.and Bool.or Bool.not Bool.beq panicWithPosWithDecl mixHash String.hash Std.Format.pretty String.Internal.append String.Internal.length Nat.repr \
  Lean.Name.beq Lean.Name.hash String.decEq instDecidableEqString instDecidableEqChar Char.toNat \
  List.toArray Array.size Array.push Array.pop Array.append Array.replicate Array.set Array.setIfInBounds \
  Array.getInternal 'Array.get!Internal' Array.foldl Array.foldr Array.filter Array.extract Array.map Array.any Array.all Array.reverse Array.range String.append 'List.get!Internal' List.get List.concat 'List.get?Internal' List.length List.set cond Ordering.then instOrdNat Ord.compare Nat.decidableForallFin instDecidableEqFin List.getD "$@"
