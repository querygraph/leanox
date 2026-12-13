#!/bin/sh
set -efu
# The compact standalone environment has no axioms. Additional Init
# roots (including library functions whose proofs use axioms) are opt-in.
set -- Nat.add Nat.mul Nat.sub Nat.pow Nat.div Nat.mod Nat.gcd Nat.ble Nat.beq \
  Eq Bool List Option Prod True False And Or Prod.swap Nat.two_mul \
  List.map List.reverse List.length List.sum List.append List.filter List.range \
  List.foldl List.foldr List.zip List.flatten List.replicate \
  panicWithPosWithDecl EmptyCollection.emptyCollection List.instEmptyCollection \
  Inhabited.default Inhabited.mk instInhabitedNat instInhabitedBool instInhabitedList \
  instInhabitedOption instInhabitedProd String.instInhabited instInhabitedPUnit instInhabitedForall \
  Add.add Mul.mul Sub.sub Div.div Mod.mod Append.append Zero.zero OfNat.ofNat \
  instAddNat instMulNat instSubNat Nat.instDiv Nat.instMod Zero.ofOfNat0 instOfNatNat \
  List.instAppend String Exists And.left And.right False.elim Iff.mp Iff.mpr \
  Ne Not Eq.symm Eq.trans congrArg Prod.ext \
  instLTNat instLENat Nat.add_zero Nat.succ_pos Nat.lt_of_lt_of_le Nat.ne_of_gt \
  List.all Bool.and Bool.or Bool.not Bool.and_comm ite \
  instDecidableEqNat Nat.decLt Nat.decLe instDecidableAnd instDecidableOr instDecidableNot \
  BEq.beq BEq.mk bne instBEqOfDecidableEq instBEqProd instBEqOption List.instBEq \
  ReflBEq.rfl ReflBEq.mk LawfulBEq.mk LawfulBEq.toReflBEq LawfulBEq.eq_of_beq \
  instLawfulBEq beq_self_eq_true Bool.false_ne_true List.instReflBEq Option.instReflBEq Option.instLawfulBEq \
  Bind.bind Pure.pure Monad.toBind Monad.toApplicative Applicative.toPure Alternative.toApplicative \
  instMonadOption instAlternativeOption Option.getD Id.run Id.instMonad Except.instMonad Unit.unit \
  liftM instMonadLiftTOfMonadLift instMonadLiftT \
  id optParam semiOutParam Function.comp List.all_cons List.flatten_cons Nat.add_comm Nat.add_assoc \
  Nat.mul_comm Nat.zero_add Nat.zero_mul Nat.mul_zero Nat.le_refl Nat.le_trans \
  Nat.lt_trans Nat.lt_succ_self Decidable.decide of_decide_eq_true Decidable.isTrue Decidable.isFalse \
  Nat.decEq Nat.le_of_lt Nat.zero_ne_one Nat.zero_le Nat.le_succ instDecidableEqBool \
  Decidable.byCases ite_eq_left ite_eq_right dite_eq_left dite_eq_right Nat.le_of_not_le Coe.coe CoeOut.coe CoeFun.coe Fin.coeToNat \
  Repr.mk Repr.reprPrec repr reprArg Repr.addAppParen Std.Format.bracket instReprBool instReprNat instReprOption \
  Hashable.mk Hashable.hash mixHash UInt64.ofNat instHashableBool instHashableNat UInt64.toNat UInt64.instOfNat \
  instHashableOption instHashableProd instHashableList instHashableString instHashableUInt64 instHashable \
  instHashableInt Neg.neg Int.instNegInt instOfNat Int.toNat \
  Std.Format.pretty reprStr Std.Format.fill \
  List.toArray Array.mk Array.toList Array.size Array.push \
  Array.pop Array.emptyWithCapacity Array.instEmptyCollection Array.instInhabited Array.instAppend \
  Array.isEmpty Array.replicate Array.setIfInBounds Array.extract Array.foldl \
  Array.foldr Array.filter Array.instGetElemNatLtSize Array.instGetElem?NatLtSize GetElem?.getElem? \
  GetElem?.getElem! GetElem.getElem List.instGetElemNatLtLength Array.instBEq Array.set \
  Lean.Name Lean.Name.mkStr Lean.Name.mkNum Lean.Name.mkSimple \
  Lean.Name.mkStr1 Lean.Name.mkStr2 Lean.Name.mkStr3 Lean.Name.mkStr4 \
  Lean.Name.mkStr5 Lean.Name.mkStr6 Lean.Name.mkStr7 Lean.Name.mkStr8 \
  Lean.Name.hash Lean.instHashableName Lean.instInhabitedName Lean.Name.instBEq \
  Lean.Name.appendCore Lean.Name.append Lean.instAppendName Char.ofNat \
  Char.toNat instDecidableEqString \
  instDecidableEqChar noConfusionEnum \
  Nat.succ.noConfusion List.cons.noConfusion Option.some.noConfusion Prod.mk.noConfusion \
  List.ctorIdx Option.ctorIdx PULift.down cond \
  Functor.map Applicative.toFunctor instFunctorOption List.instFunctor \
  Seq.seq SeqLeft.seqLeft SeqRight.seqRight Applicative.toSeq Applicative.toSeqLeft Applicative.toSeqRight \
  Bind.kleisliLeft Bind.kleisliRight Bind.bindLeft orM andM instToBoolBool \
  HOrElse.hOrElse HAndThen.hAndThen instHOrElseOfOrElse instHAndThenOfAndThen Option.instOrElse \
  Membership.mem List.instMembership Dvd.dvd Nat.instDvd \
  HShiftLeft.hShiftLeft HShiftRight.hShiftRight instHShiftLeftOfShiftLeft instHShiftRightOfShiftRight \
  Nat.instShiftLeft Nat.instShiftRight HAnd.hAnd HOr.hOr HXor.hXor Complement.complement \
  instHAndOfAndOp instHOrOfOrOp instHXorOfXorOp \
  "$@"
exec "$(lean --print-prefix)/bin/leanexport" Init -- "$@"
