"""Check unmodified source files installed with the pinned Lean toolchain."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
import os
from subprocess import CalledProcessError, STDOUT, check_output, run
import sys
import tempfile

checker, *options = sys.argv[1:]
extensions = (options[options.index("--extensions") + 1] if "--extensions" in options
              else Path(checker).parent.parent / "test/compare_extensions.exe")
root = Path(check_output(["lean", "--print-prefix"], text=True).strip())
lib = root / "lib/lean"


def construction_names(owner):
    return tuple(owner + "." + name for name in
                 ("ctorIdx", "noConfusionType", "noConfusion", "mk.noConfusion"))


def members(owner, fields):
    return tuple(owner + "." + name for name in fields.split())


def http_enum_bodies(name):
    yield from members("Std.Http." + name, "ofNat ofNat_ctorIdx instToString.match_1 instToString")
    yield "Std.Http.instDecidableEq" + name


def size_bodies(owner, ctors):
    yield from members(owner, "_sizeOf_1 _sizeOf_inst")
    for ctor in members(owner, ctors):
        yield ctor + ".sizeOf_spec"


def eliminators(owner, ctors, with_fields):
    yield from members(owner, "recOn casesOn ctorIdx ctorIdx._impl ctorElimType ctorElim noConfusionType noConfusion")
    for ctor in members(owner, ctors):
        yield ctor + ".elim"
    for ctor in members(owner, with_fields):
        yield ctor + ".noConfusion"


def modifier_checks():
    # Pin names independently of both binaries. Only the classifiers
    # listed in bodies have structurally identical implementations.
    letters = "G u y D M L d Q q Y w W E e c F a b B h K k H m s S A n N V z v O X x Z"
    families = [
        ("Text", "short full narrow twoLetterShort", ""),
        ("Number", "mk", "mk"),
        ("Fraction", "nano truncated", "truncated"),
        ("Year", "any twoDigit fourDigit extended", "extended"),
        ("ZoneId", "unknown short full", ""),
        ("ZoneName", "short full", ""),
        ("OffsetX", "hour hourMinute hourMinuteColon hourMinuteSecond hourMinuteSecondColon", ""),
        ("OffsetO", "short full", ""),
        ("OffsetZ", "hourMinute full hourMinuteSecondColon", ""),
        ("DayPeriod", "am pm noon midnight", ""),
        ("ExtendedDayPeriod", "midnight night morning noon afternoon evening", ""),
        ("Modifier", letters, letters),
    ]
    yield from members("Std.Time", "classifyNumberText Year.classify OffsetO.classify OffsetZ.classify")
    for name, ctors, _ in families:
        owner = "Std.Time." + name
        yield owner
        yield from members(owner, ctors + " rec")
        yield "Std.Time.instRepr" + name + ".repr"
    yield "--bodies"
    yield from members("Std.Time", "Text.classify Fraction.classify ZoneId.classify ZoneName.classify "
                       "OffsetX.classify parseModifier")
    for name, ctors, fields in families:
        owner = "Std.Time." + name
        if name == "Number":
            yield from construction_names(owner)
            yield from members(owner, "recOn casesOn padding mk._flat_ctor")
        else:
            yield from eliminators(owner, ctors, fields)
        yield from size_bodies(owner, ctors)
        yield from members("Std.Time", f"instRepr{name} instInhabited{name}.default instInhabited{name}")


def map_iterators(owner, iterator):
    for namespace in ("Raw.", ""):
        for method in ("toList", "toListRev", "toArray"):
            suffix = "_eq_toList_map_snd" if (method, iterator) == ("toList", "valuesIter") else ""
            yield f"Std.{owner}.{namespace}{method}_{iterator}{suffix}"


def array_arithmetic(kind):
    # Nat and Int share all eight bounds. Int powers already have
    # Lean's HPow head, while Nat powers take the primitive path.
    convert = """sum_replicate sum_append sum_eq_foldl prod_append prod_eq_foldl
        min_mul_length_le_sum mul_length_le_sum_of_min?_eq_some
        min_le_sum_div_length le_sum_div_length_of_min?_eq_some
        sum_le_max_mul_length sum_le_max_mul_length_of_max?_eq_some
        sum_div_length_le_max sum_div_length_le_max_of_max?_eq_some""".split()
    structural = ["sum_reverse", "prod_reverse"]
    if kind == "Nat":
        convert.append("prod_replicate")
        structural.extend(["sum_pos_iff_exists_pos", "sum_eq_zero_iff_forall_eq",
                           "prod_pos_iff_forall_pos", "prod_eq_zero_iff_exists_zero"])
    else:
        structural.append("prod_replicate")
    def names(methods):
        return [f"Array.{name}_{kind.lower()}" for name in methods]
    return (f"Init/Data/Array/{kind}", "--names", "--convert", *names(convert),
            "--signatures", *names(structural))


files = [
    ("Init/Data/Int/DivMod/Pow", "--names", *members("Int", "dvd_pow ediv_pow tdiv_pow fdiv_pow")),
    ("Std/Data/DHashMap/Internal/HashesTo", "--names",
     *members("Std.DHashMap.Internal.List", "hashesTo_nil hashesTo_nil._simp_1"), "--levels",
     *members("Std.DHashMap.Internal.List", "hashesTo_cons HashesTo.containsKey_eq_false")),
    ("Init/Data/String/Lemmas/Search", "--names",
     *members("String", "Slice.Pos.le_find Slice.Pos.le_find._simp_1 Pos.le_find Pos.le_find._simp_1 "
              "front?_toSlice front?_eq_get? front?_eq front_toSlice front_eq "
              "back?_toSlice back?_eq_get? back?_eq back_toSlice back_eq")),
    array_arithmetic("Nat"),
    array_arithmetic("Int"),
    ("Init/Data/Fin/Log2", "Fin.log2"),
    ("Init/Data/Fin/MinMax", "--defeq", "Fin.instMin", "Fin.instMax", "--signatures",
     "Fin.val_min", "Fin.val_max"),
    ("Init/Data/Nat/Order", "Nat.instIsLinearOrder", "Nat.instLawfulOrderLT",
     "Nat.instLawfulOrderMin", "Nat.instLawfulOrderMax"),
    ("Init/Data/List/Nat/Prod", "--names", "--convert",
     *members("List", "prod_append_nat prod_replicate_nat prod_eq_foldl_nat"), "--signatures",
     *members("List", "prod_eq_zero_iff_exists_zero_nat prod_pos_iff_forall_pos_nat prod_reverse_nat")),
    ("Init/Data/Vector/Nat", "--names", "--convert",
     *members("Vector", "sum_append_nat sum_replicate_nat sum_eq_foldl_nat "
              "prod_append_nat prod_replicate_nat prod_eq_foldl_nat"), "--signatures",
     *members("Vector", "sum_pos_iff_exists_pos_nat sum_eq_zero_iff_forall_eq_nat sum_reverse_nat "
              "prod_pos_iff_forall_pos_nat prod_eq_zero_iff_exists_zero_nat prod_reverse_nat")),
    ("Init/Data/Nat/Package", "Nat.instLawfulOrderBEq"),
    ("Init/Data/String/Lemmas/Hashable", "String.hash_eq", "String.Slice.hash_eq",
     "String.Slice.instLawfulHashable"),
    ("Init/Data/String/Lemmas/TakeDrop", "--convert",
     "String.Slice.toList_copy_dropEnd", "String.Slice.toList_copy_takeEnd",
     "String.toList_copy_dropEnd", "String.toList_copy_takeEnd", "--signatures",
     "String.Slice.drop_eq_sliceFrom", "String.Slice.toList_copy_drop",
     "String.Slice.dropEnd_eq_sliceTo", "String.Slice.take_eq_sliceTo",
     "String.Slice.toList_copy_take", "String.Slice.takeEnd_eq_sliceFrom",
     "String.drop_toSlice", "String.toList_copy_drop", "String.dropEnd_toSlice",
     "String.take_toSlice", "String.toList_copy_take", "String.takeEnd_toSlice"),
    ("Std/Data/DHashMap/IteratorLemmas", "--convert",
     "Std.DHashMap.Internal.AssocList.step_iter_nil",
     "Std.DHashMap.Internal.AssocList.step_iter_cons",
     *map_iterators("DHashMap", "valuesIter"), "--signatures",
     *map_iterators("DHashMap", "keysIter"), "--levels",
     "Std.DHashMap.Internal.AssocList.toList_iter", *map_iterators("DHashMap", "iter")),
    ("Std/Data/HashMap/IteratorLemmas",
     *map_iterators("HashMap", "keysIter"), *map_iterators("HashMap", "valuesIter"),
     "--levels", *map_iterators("HashMap", "iter")),
    ("Std/Data/HashSet/IteratorLemmas", "Std.HashSet.Raw.toList_iter",
     "Std.HashSet.Raw.toListRev_iter", "Std.HashSet.Raw.toArray_iter",
     "Std.HashSet.toList_iter", "Std.HashSet.toListRev_iter", "Std.HashSet.toArray_iter"),
    ("Std/Data/TreeSet/AdditionalOperations", "--bodies", *members("Std.TreeSet", "getGE getGT getLE getLT")),
    ("Std/Data/TreeSet/Iterator", "Std.TreeSet.toList_iter", "--bodies", "Std.TreeSet.iter"),
    ("Std/Data/TreeSet/Raw/Iterator", "Std.TreeSet.Raw.toList_iter", "--bodies", "Std.TreeSet.Raw.iter"),
    ("Init/Data/ToString/Basic", "--defeq-family", "ToString",
     "instToStringDecidable", "instToStringOption", "instToStringId", "instToStringId_1",
     "instToStringSum", "instToStringProd", "instToStringSigma", "instToStringExcept",
     "instReprExcept", "ToString.noConfusionType", "ToString.noConfusion", "ToString.mk.noConfusion",
     "--signatures", "ToString", "ToString.mk", "ToString.rec", "--bodies",
     *members("ToString", "casesOn recOn ctorIdx toString mk._flat_ctor"), "addParenHeuristic",
     "instToStringUInt16", "instToStringRaw_1", "instToStringChar", "instToStringUInt32",
     "instToStringFin", "instToStringFormat", "instToStringRaw", "instToStringPUnit",
     "instToStringULift", "instToStringSubtype", "instToStringNat", "instToStringUInt8",
     "instToStringBool", "instToStringUInt64", "instToStringUSize", "instToStringString"),
    ("Init/Data/OfScientific/Basic", "OfScientific"),
    ("Init/Grind/ToInt", "Lean.Grind.ToInt"),
    ("Init/Data/Option/Coe", "optionCoe"),
    ("Lean/Compiler/LCNF/Simp/Config",
     "Lean.Compiler.LCNF.Simp.Config",
     "Lean.Compiler.LCNF.Simp.Config.inlineDefs._default",
     "Lean.Compiler.LCNF.Simp.instInhabitedConfig",
     "Lean.Compiler.LCNF.Simp.instInhabitedConfig.default"),
    ("Lean/Meta/Tactic/Grind/Arith/Types",
     "Lean.Meta.Grind.Arith.State",
     "Lean.Meta.Grind.Arith.instInhabitedState"),
    ("Std/Http/Data/URI/Config",
     "Std.Http.URI.Config",
     "Std.Http.URI.Config.maxHostLength._default"),
    ("Lean/Meta/ArgsPacker/Basic",
     "Lean.Meta.ArgsPacker",
     "Lean.Meta.instInhabitedArgsPacker"),
    ("Init/Data/Option/BasicAux", "Option.get!"),
    ("Init/Data/Option/Function", "Option.map_injective"),
    ("Std/Data/Iterators/Producers/Empty", "Std.Iter.empty"),
    ("Std/Data/Iterators/Producers/Slice", "Std.Slice.iter"),
    ("Init/Task", "--helper", "--bodies", "Task.mapList"),
    ("Init/Data/Iterators/Consumers/Total", "--names", "Std.Iter.Total", "Std.Iter.Total.mk",
     "Std.Iter.Total.it", "Std.Iter.Total.rec", "Std.Iter.Total.recOn",
     "Std.Iter.Total.casesOn", "--bodies", *construction_names("Std.Iter.Total"), "Std.Iter.ensureTermination"),
    ("Init/Data/Iterators/Consumers/Monadic/Total", "--names", "Std.IterM.Total", "Std.IterM.Total.mk",
     "Std.IterM.Total.it", "Std.IterM.Total.rec", "Std.IterM.Total.recOn",
     "Std.IterM.Total.casesOn", "--bodies", *construction_names("Std.IterM.Total"), "Std.IterM.ensureTermination"),
    ("Lean/Util/LakePath", "--option-callback", "Lean.determineLakePath"),
    ("Lean/Elab/Tactic/VCGen/RuleCache", "Lean.Elab.Tactic.VCGen.mkBackwardRuleFromSpecCached",
     "Lean.Elab.Tactic.VCGen.mkBackwardRuleForSplitCached", "Lean.Elab.Tactic.VCGen.mkLatticeOpRuleCached",
     "Lean.Elab.Tactic.VCGen.mkFrameBackwardRuleCached"),
    ("Lean/Meta/Tactic/Grind/ReflCmp", "Lean.Meta.Grind.getReflCmpThm?", "Lean.Meta.Grind.propagateReflCmp"),
    ("Lean/Meta/Tactic/Grind/LawfulEqCmp", "Lean.Meta.Grind.getLawfulEqCmpThm?",
     "Lean.Meta.Grind.propagateLawfulEqCmp"),
    ("Std/Time/Format/Modifier", *modifier_checks()),
    ("Std/Http/Protocol/H1/Message", "--cases", "Std.Http.Protocol.H1.Direction",
     *members("Std.Http.Protocol.H1", "Direction.swap instBEqDirection.beq Message.Head "
              "Message.Head.headers Message.Head.setHeaders Message.Head.version Message.Head.shouldKeepAlive "
              "instReprHead instEncodeV11Head instEmptyCollectionHead"),
     "--signatures", "Std.Http.Protocol.H1.Direction", "Std.Http.Protocol.H1.Message.Head.getSize",
     *members("Std.Http.Protocol.H1.Direction", "receiving sending rec"), "--bodies",
     *size_bodies("Std.Http.Protocol.H1.Direction", "receiving sending"),
     *eliminators("Std.Http.Protocol.H1.Direction", "receiving sending", ""),
     "Std.Http.Protocol.H1.instBEqDirection"),
    ("Std/Http/Data/Body/Length", "--cases", "Std.Http.Body.Length",
     *members("Std.Http.Body.Length", "isChunked isFixed"),
     "Std.Http.Body.instReprLength.repr", "Std.Http.Body.instBEqLength.beq",
     "--signatures", "Std.Http.Body.Length", *members("Std.Http.Body.Length", "chunked fixed rec"), "--bodies",
     *size_bodies("Std.Http.Body.Length", "chunked fixed"),
     *eliminators("Std.Http.Body.Length", "chunked fixed", "fixed"),
     "Std.Http.Body.instReprLength", "Std.Http.Body.instBEqLength"),
    ("Std/Http/Data/Version", "--names", "--cases", "Std.Http.Version", "Std.Http.Version.toNumber",
     *members("Std.Http", "instReprVersion.repr instBEqVersion.beq instDecidableEqVersion"),
     "--signatures", "--all", "Std.Http.Version",
     *members("Std.Http.Version", "v10 v11 v20 v30 rec ofNumber? ofString? ofString! instToString"), "--bodies",
     *http_enum_bodies("Version"),
     *size_bodies("Std.Http.Version", "v10 v11 v20 v30"),
     *eliminators("Std.Http.Version", "v10 v11 v20 v30", ""),
     *members("Std.Http", "instReprVersion instInhabitedVersion.default instInhabitedVersion instBEqVersion")),
    ("Std/Tactic/BVDecide/LRAT/Actions", "--names", "Std.Tactic.BVDecide.LRAT.Action",
     *members("Std.Tactic.BVDecide.LRAT.Action", "addEmpty addRup addRat del rec toString "
              "ctorElimType ctorElim addRat.elim noConfusionType noConfusion"),
     *members("Std.Tactic.BVDecide.LRAT", "instBEqAction.beq instReprAction.repr"), "--levels",
     *members("Std.Tactic.BVDecide.LRAT", "Action.addRat.noConfusion instInhabitedAction "
              "instBEqAction instReprAction instToStringAction"), "--bodies",
     *size_bodies("Std.Tactic.BVDecide.LRAT.Action", "addEmpty addRup addRat del"),
     *members("Std.Tactic.BVDecide.LRAT.Action", "recOn casesOn ctorIdx ctorIdx._impl addEmpty.elim addRup.elim del.elim "
              "addEmpty.noConfusion addRup.noConfusion del.noConfusion"),
     *members("Std.Tactic.BVDecide.LRAT", "instInhabitedAction.default IntAction")),
    ("Std/Http/Protocol/H1/Event", "--names", "Std.Http.Protocol.H1.Event",
     *members("Std.Http.Protocol.H1.Event", "endHeaders needMoreData failed close closeBody needAnswer next continue rec"),
     "Std.Http.Protocol.H1.instReprEvent.repr", "--bodies",
     *eliminators("Std.Http.Protocol.H1.Event", "endHeaders needMoreData failed close closeBody needAnswer next continue",
                  "endHeaders needMoreData failed"),
     *members("Std.Http.Protocol.H1", "instInhabitedEvent.default instInhabitedEvent instReprEvent")),
    ("Init/Data/Int/Repr", "--names", "Int.repr", "--bodies", "Int.instRepr"),
    ("Lean/Meta/Tactic/Grind/SynthInstance", "--names"),
    ("Lean/Meta/CheckTactic", "Lean.Meta.CheckTactic.matchCheckGoalType", "--bodies",
     "Lean.Meta.CheckTactic.mkCheckGoalType"),
    # All 45 signatures, the four constructions, all 33 instances and the export.
    ("Lean/Server/Test/Refs", "--names", *members("Lean.Server.Test.Refs", "Test6 Test6.mk Test6.rec"),
     "--bodies", "LeanServerTestRefsTest0", "Lean.Server.Test.LeanServerTestRefsTest0'",
     *members("Lean.Server.Test.Refs", "Test1 Test2 Test3 Test4 Test5 Test6.recOn test7 test8 test9 test10")),
    ("Lean/Server/FileSource", "--names", "Lean.Lsp.CompletionItem.getFileSource!",
     *("Lean.Lsp.FileSource" + suffix for suffix in
       ("", ".casesOn", ".fileSource", ".mk", ".mk._flat_ctor", ".rec", ".recOn")),
     "--bodies", *construction_names("Lean.Lsp.FileSource"), *("Lean.Lsp.instFileSource" + suffix for suffix in """
        CodeActionParams CompletionItem CompletionParams DeclarationParams DefinitionParams
        DidChangeTextDocumentParams DidCloseTextDocumentParams DidOpenTextDocumentParams
        DidSaveTextDocumentParams DocumentColorParams DocumentHighlightParams DocumentSymbolParams
        FoldingRangeParams HoverParams InlayHintParams Location PlainGoalParams PlainTermGoalParams
        ReferenceParams RpcCallParams RpcConnectParams RpcKeepAliveParams RpcReleaseParams
        SemanticTokensParams SemanticTokensRangeParams SignatureHelpParams TextDocumentEdit
        TextDocumentIdentifier TextDocumentItem TextDocumentPositionParams TypeDefinitionParams
        VersionedTextDocumentIdentifier WaitForDiagnosticsParams""".split())),
    ("Lean/Meta/Sym/DSimp/Forall", "--helper", "--bodies", "Lean.Meta.Sym.DSimp.dsimpForall"),
    ("Lean/Meta/Sym/DSimp/Let", "--helper", "--bodies", "Lean.Meta.Sym.DSimp.dsimpLet"),
    ("Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/Append",
     "--defeq-family", "Std.Tactic.BVDecide.BVExpr.bitblast.AppendTarget",
     "Std.Tactic.BVDecide.BVExpr.bitblast.blastAppend", "--signatures",
     "Std.Tactic.BVDecide.BVExpr.bitblast.instLawfulVecOperatorAppendTargetBlastAppend",
     "Std.Tactic.BVDecide.BVExpr.bitblast.AppendTarget",
     *members("Std.Tactic.BVDecide.BVExpr.bitblast.AppendTarget", "mk lw rw lhs rhs h")),
    ("Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/GetLsbD",
     "Std.Tactic.BVDecide.BVPred.GetLsbDTarget",
     *members("Std.Tactic.BVDecide.BVPred.GetLsbDTarget", "mk w vec idx"), "--bodies",
     "Std.Tactic.BVDecide.BVPred.blastGetLsbD"),
    ("Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/Eq",
     "--defeq", "Std.Tactic.BVDecide.BVPred.mkEq", "--signatures",
     "Std.Tactic.BVDecide.BVPred.instLawfulOperatorBinaryRefVecMkEq"),
    ("Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/Reverse",
     "--defeq", "Std.Tactic.BVDecide.BVExpr.bitblast.blastReverse", "--signatures",
     "Std.Tactic.BVDecide.BVExpr.bitblast.instLawfulVecOperatorRefVecBlastReverse"),
    ("Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/Not",
     "Std.Tactic.BVDecide.BVExpr.bitblast.instLawfulVecOperatorRefVecBlastNot", "--bodies",
     "Std.Tactic.BVDecide.BVExpr.bitblast.blastNot"),
    ("Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Lemmas/Basic",
     "Std.Tactic.BVDecide.BVExpr.Assignment.toAIGAssignment_apply", "--bodies",
     "Std.Tactic.BVDecide.BVExpr.Assignment.toAIGAssignment"),
    ("Std/Tactic/BVDecide/LRAT/Internal/Add",
     "Std.Tactic.BVDecide.LRAT.Internal.State.add_toCNF_eq_toCNF_add",
     "Std.Tactic.BVDecide.LRAT.Internal.State.entails_add_of_entails_clause", "--bodies",
     "Std.Tactic.BVDecide.LRAT.Internal.State.add"),
    ("Std/Data/DHashMap/RawDef", "--names", "--levels", "--all"),
    ("Lean/Meta/Tactic/Grind/Order/OrderM", "--names", "--all", "--bodies",
     *members("Lean.Meta.Grind.Order.OrderM.Context", "_sizeOf_1 _sizeOf_inst mk.sizeOf_spec")),
    ("Std/Data/Internal/List/Defs", "--names", "--levels", "--all"),
    ("Std/Data/Iterators/Lemmas/Consumers/Monadic/Set", "--names", "--all", "--bodies", "--equations"),
    ("Std/Data/DTreeMap/Raw/Iterator", "--names", "--levels", "--all", "--bodies", "--equations"),
    ("Std/Data/TreeMap/Raw/Iterator", "--names", "--levels", "--all", "--bodies", "--equations"),
    ("Std/Data/DTreeMap/Iterator", "Std.DTreeMap.keysIter_toList",
     "Std.DTreeMap.valuesIter_toList", "--levels", "Std.DTreeMap.toList_iter", "--bodies",
     "Std.DTreeMap.iter", "Std.DTreeMap.keysIter", "Std.DTreeMap.valuesIter"),
    ("Init/Data/Subtype/OrderExtra", "--bodies", "instOrdSubtype"),
    ("Init/Data/String/Iter/Basic", "--bodies", "Std.Iter.toStringList", "Std.Iter.toStringArray"),
    ("Lean/Compiler/BorrowedAnnotation", "--bodies", "Lean.markBorrowed", "Lean.isMarkedBorrowed"),
    ("Lean/Data/DeclarationRange", "Lean.DeclarationRange", "Lean.DeclarationRange.mk",
     "Lean.DeclarationRange.rec", "Lean.instDecidableEqDeclarationRange",
     "Lean.instReprDeclarationRange.repr", "Lean.DeclarationRanges", "Lean.DeclarationRanges.mk",
     "Lean.DeclarationRanges.rec", "Lean.instReprDeclarationRanges.repr", "Lean.DeclarationLocation",
     "Lean.DeclarationLocation.mk", "Lean.DeclarationLocation.rec",
     "Lean.instDecidableEqDeclarationLocation", "Lean.instReprDeclarationLocation.repr", "--bodies",
     "Lean.DeclarationRange.recOn", "Lean.DeclarationRange.casesOn", "Lean.DeclarationRange.pos",
     "Lean.DeclarationRange.charUtf16", "Lean.DeclarationRange.endPos",
     "Lean.DeclarationRange.endCharUtf16", "Lean.instInhabitedDeclarationRange.default",
     "Lean.instInhabitedDeclarationRange", "Lean.instReprDeclarationRange",
     "Lean.instToExprDeclarationRange", "Lean.DeclarationRanges.recOn",
     "Lean.DeclarationRanges.casesOn", "Lean.DeclarationRanges.range",
     "Lean.DeclarationRanges.selectionRange", "Lean.instInhabitedDeclarationRanges.default",
     "Lean.instInhabitedDeclarationRanges", "Lean.instReprDeclarationRanges",
     "Lean.instToExprDeclarationRanges", "Lean.DeclarationLocation.recOn",
     "Lean.DeclarationLocation.casesOn", "Lean.DeclarationLocation.module",
     "Lean.DeclarationLocation.range", "Lean.instInhabitedDeclarationLocation.default",
     "Lean.instInhabitedDeclarationLocation", "Lean.instReprDeclarationLocation"),
    ("Lean/Data/OpenDecl", "Lean.OpenDecl", "Lean.OpenDecl.simple", "Lean.OpenDecl.explicit",
     "Lean.OpenDecl.rec", "Lean.instBEqOpenDecl.beq", "Lean.OpenDecl.instToString", "--bodies",
     "Lean.OpenDecl.recOn", "Lean.OpenDecl.casesOn", "Lean.instBEqOpenDecl",
     "Lean.OpenDecl.instInhabited", "Lean.rootNamespace", "Lean.removeRoot"),
    ("Lean/Meta/Sym/Arith/ToExpr", "Lean.Meta.Sym.Arith.ofMon", "Lean.Meta.Sym.Arith.ofPoly",
     "Lean.Meta.Sym.Arith.ofRingExpr", "--bodies", "Lean.Meta.Sym.Arith.ofPower",
     "Lean.Meta.Sym.Arith.instToExprPower", "Lean.Meta.Sym.Arith.instToExprMon",
     "Lean.Meta.Sym.Arith.instToExprPoly", "Lean.Meta.Sym.Arith.instToExprExpr"),
    ("Lean/Meta/Tactic/Grind/AC/ToExpr", "--names", "--all",
     "--bodies", "Lean.Meta.Grind.AC.instToExprSeq", "Lean.Meta.Grind.AC.instToExprExpr"),
    ("Lean/Meta/Tactic/Grind/Arith/Linear/ToExpr", "--names", "--all", "--bodies",
     "Lean.Meta.Grind.Arith.Linear.instToExprPoly", "Lean.Meta.Grind.Arith.Linear.instToExprExpr"),
    ("Lean/Meta/Tactic/Grind/CastLike", "Lean.Meta.Grind.isCastLikeFn", "--bodies",
     "Lean.Meta.Grind.isCastLikeDeclName", "Lean.Meta.Grind.isCastLikeApp"),
    ("Lean/Meta/Tactic/Rename", "Lean.MVarId.rename"),
    ("Std/Http/Data/Request", "Std.Http.Request.Head", "Std.Http.Request.Head.mk",
     "Std.Http.Request.Head.rec", "Std.Http.Request.instReprHead.repr", "Std.Http.Request",
     "Std.Http.Request.mk", "Std.Http.Request.rec", "Std.Http.Request.Builder",
     "Std.Http.Request.Builder.mk", "Std.Http.Request.Builder.rec",
     "Std.Http.Request.instToStringHead", "Std.Http.Request.instEncodeV11Head",
     "Std.Http.Request.Builder.method", "Std.Http.Request.Builder.version",
     "Std.Http.Request.Builder.uri", "Std.Http.Request.Builder.uri!",
     "Std.Http.Request.Builder.headers", "Std.Http.Request.Builder.header",
     "Std.Http.Request.Builder.header!", "Std.Http.Request.Builder.header?",
     "Std.Http.Request.Builder.headerOpt", "Std.Http.Request.Builder.extension", "--bodies",
     "Std.Http.Request.Head.recOn", "Std.Http.Request.Head.casesOn", "Std.Http.Request.Head.method",
     "Std.Http.Request.Head.version", "Std.Http.Request.Head.uri", "Std.Http.Request.Head.headers",
     "Std.Http.Request.instInhabitedHead.default", "Std.Http.Request.instInhabitedHead",
     "Std.Http.Request.instReprHead", "Std.Http.Request.recOn", "Std.Http.Request.casesOn",
     "Std.Http.Request.line", "Std.Http.Request.body", "Std.Http.Request.extensions",
     "Std.Http.instInhabitedRequest.default", "Std.Http.instInhabitedRequest",
     "Std.Http.Request.Builder.recOn", "Std.Http.Request.Builder.casesOn",
     "Std.Http.Request.Builder.line", "Std.Http.Request.Builder.extensions", "Std.Http.Request.new",
     "Std.Http.Request.Builder.body", "Std.Http.Request.get", "Std.Http.Request.post",
     "Std.Http.Request.put", "Std.Http.Request.delete", "Std.Http.Request.patch",
     "Std.Http.Request.head", "Std.Http.Request.options", "Std.Http.Request.connect",
     "Std.Http.Request.trace"),
    ("Lean/Compiler/LCNF/Util", "Lean.Compiler.LCNF.getCtorArity?", "--bodies",
     "Lean.Compiler.LCNF.isCompilerRelevantMData", "Lean.Compiler.LCNF.isLcCast?",
     "Lean.Compiler.LCNF.builtinRuntimeTypes", "Lean.Compiler.LCNF.isRuntimeBuiltinType"),
    ("Lean/Elab/Command/Scope", "Lean.Elab.Command.Scope", "Lean.Elab.Command.Scope.mk",
     "Lean.Elab.Command.Scope.rec", "--bodies", "Lean.Elab.Command.Scope.recOn",
     "Lean.Elab.Command.Scope.casesOn", "Lean.Elab.Command.Scope.header",
     "Lean.Elab.Command.Scope.opts", "Lean.Elab.Command.Scope.currNamespace",
     "Lean.Elab.Command.Scope.openDecls", "Lean.Elab.Command.Scope.levelNames",
     "Lean.Elab.Command.Scope.varDecls", "Lean.Elab.Command.Scope.varUIds",
     "Lean.Elab.Command.Scope.includedVars", "Lean.Elab.Command.Scope.omittedVars",
     "Lean.Elab.Command.Scope.isNoncomputable", "Lean.Elab.Command.Scope.isPublic",
     "Lean.Elab.Command.Scope.isMeta", "Lean.Elab.Command.Scope.attrs",
     "Lean.Elab.Command.instInhabitedScope.default", "Lean.Elab.Command.instInhabitedScope"),
    ("Lean/Elab/Tactic/VCGen/WPApp", "Lean.Elab.Tactic.VCGen.WPApp",
     "Lean.Elab.Tactic.VCGen.WPApp.mk", "Lean.Elab.Tactic.VCGen.WPApp.rec",
     "Lean.Elab.Tactic.VCGen.WPApp.Prog", "Lean.Elab.Tactic.VCGen.WPApp.M",
     "Lean.Elab.Tactic.VCGen.WPApp.Value", "Lean.Elab.Tactic.VCGen.WPApp.Pred",
     "Lean.Elab.Tactic.VCGen.WPApp.EPosts", "Lean.Elab.Tactic.VCGen.WPApp.instWP",
     "Lean.Elab.Tactic.VCGen.WPApp.prog", "Lean.Elab.Tactic.VCGen.WPApp.post",
     "Lean.Elab.Tactic.VCGen.isWPApp?", "--bodies", "Lean.Elab.Tactic.VCGen.WPApp.recOn",
     "Lean.Elab.Tactic.VCGen.WPApp.casesOn", "Lean.Elab.Tactic.VCGen.WPApp.expr",
     "Lean.Elab.Tactic.VCGen.WPApp.head", "Lean.Elab.Tactic.VCGen.WPApp.args",
     "Lean.Elab.Tactic.VCGen.WPApp.excessArgs", "Lean.Elab.Tactic.VCGen.WPApp.wp"),
    ("Lean/Meta/Sym/Simp/Goal", "Lean.Meta.Sym.SimpGoalResult",
     "Lean.Meta.Sym.SimpGoalResult.noProgress", "Lean.Meta.Sym.SimpGoalResult.closed",
     "Lean.Meta.Sym.SimpGoalResult.goal", "Lean.Meta.Sym.SimpGoalResult.rec",
     "Lean.Meta.Sym.SimpGoalResult.toOption", "Lean.Meta.Sym.SimpGoalResult.ignoreNoProgress",
     "Lean.Meta.Sym.Simp.Result.toSimpGoalResult", "Lean.Meta.Sym.simpGoalIgnoringNoProgress",
     "--bodies", "Lean.Meta.Sym.SimpGoalResult.recOn", "Lean.Meta.Sym.SimpGoalResult.casesOn",
     "Lean.Meta.Sym.simpGoal"),
    ("Lean/Meta/Sym/Simp/Result", "Lean.Meta.Sym.Simp.Result.isRfl",
     "Lean.Meta.Sym.Simp.mkEqTransResult", "Lean.Meta.Sym.Simp.Result.markAsDone",
     "Lean.Meta.Sym.Simp.Result.markAsNotDone", "Lean.Meta.Sym.Simp.Result.getResultExpr", "--bodies",
     "Lean.Meta.Sym.Simp.mkEqTrans"),
    ("Lean/Meta/Tactic/Delta", "Lean.Meta.delta?", "Lean.Meta.deltaExpand", "--bodies",
     "Lean.MVarId.deltaTarget", "Lean.MVarId.deltaLocalDecl"),
    ("Lean/Util/FVarSubset", "Lean.Expr.fvarsSubset"),
    ("Std/Time/Format/DateFormat",
     "Std.Time.DayPeriodSymbols", "Std.Time.DayPeriodSymbols.mk", "Std.Time.DayPeriodSymbols.rec",
     "Std.Time.instReprDayPeriodSymbols.repr", "Std.Time.DateFormatSymbols",
     "Std.Time.DateFormatSymbols.mk", "Std.Time.DateFormatSymbols.rec",
     "Std.Time.DateFormatSymbols.enUS", "Std.Time.DateFormat", "Std.Time.DateFormat.mk",
     "Std.Time.DateFormat.rec", "Std.Time.DateFormat.enUS", "--bodies",
     "Std.Time.DayPeriodSymbols.recOn", "Std.Time.DayPeriodSymbols.casesOn",
     "Std.Time.DayPeriodSymbols.am", "Std.Time.DayPeriodSymbols.pm", "Std.Time.DayPeriodSymbols.noon",
     "Std.Time.DayPeriodSymbols.midnight", "Std.Time.DayPeriodSymbols.mk._flat_ctor",
     "Std.Time.instReprDayPeriodSymbols", "Std.Time.instInhabitedDayPeriodSymbols.default",
     "Std.Time.instInhabitedDayPeriodSymbols", "Std.Time.DateFormatSymbols.recOn",
     "Std.Time.DateFormatSymbols.casesOn", "Std.Time.DateFormatSymbols.monthLong",
     "Std.Time.DateFormatSymbols.monthShort", "Std.Time.DateFormatSymbols.monthNarrow",
     "Std.Time.DateFormatSymbols.weekdayLong", "Std.Time.DateFormatSymbols.weekdayShort",
     "Std.Time.DateFormatSymbols.weekdayNarrow", "Std.Time.DateFormatSymbols.weekdayTwoLetter",
     "Std.Time.DateFormatSymbols.eraShort", "Std.Time.DateFormatSymbols.eraLong",
     "Std.Time.DateFormatSymbols.eraNarrow", "Std.Time.DateFormatSymbols.quarterShort",
     "Std.Time.DateFormatSymbols.quarterLong", "Std.Time.DateFormatSymbols.quarterNarrow",
     "Std.Time.DateFormatSymbols.amShort", "Std.Time.DateFormatSymbols.pmShort",
     "Std.Time.DateFormatSymbols.amLong", "Std.Time.DateFormatSymbols.pmLong",
     "Std.Time.DateFormatSymbols.amNarrow", "Std.Time.DateFormatSymbols.pmNarrow",
     "Std.Time.DateFormatSymbols.dayPeriodShort", "Std.Time.DateFormatSymbols.dayPeriodLong",
     "Std.Time.DateFormatSymbols.dayPeriodNarrow", "Std.Time.DateFormatSymbols.extendedDayPeriodShort",
     "Std.Time.DateFormatSymbols.extendedDayPeriodLong",
     "Std.Time.DateFormatSymbols.extendedDayPeriodNarrow", "Std.Time.DateFormatSymbols.mk._flat_ctor",
     "Std.Time.DateFormat.recOn", "Std.Time.DateFormat.casesOn", "Std.Time.DateFormat.firstDayOfWeek",
     "Std.Time.DateFormat.minimalDaysInFirstWeek", "Std.Time.DateFormat.symbols",
     "Std.Time.DateFormat.mk._flat_ctor"),
    ("Std/Data/Iterators/Producers/Monadic/Vector", "--names",
     "--bodies", "Vector.iterFromIdxM", "Vector.iterM"),
    ("Std/Data/Iterators/Producers/Vector",
     "--bodies", "Vector.iterFromIdx", "Vector.iter"),
    ("Std/Data/Iterators/Producers/Range",
     "--bodies", "Std.Rcc.iter", "Std.Rco.iter", "Std.Rci.iter", "Std.Roc.iter", "Std.Roo.iter",
     "Std.Roi.iter", "Std.Ric.iter", "Std.Rio.iter", "Std.Rii.iter"),
    ("Lean/Meta/Match/MVarRenaming",
     "Lean.Meta.MVarRenaming", "Lean.Meta.MVarRenaming.mk", "Lean.Meta.MVarRenaming.rec",
     "Lean.Meta.MVarRenaming.map._default", "Lean.Meta.MVarRenaming.apply", "--bodies",
     "Lean.Meta.MVarRenaming.recOn", "Lean.Meta.MVarRenaming.casesOn", "Lean.Meta.MVarRenaming.map",
     "Lean.Meta.MVarRenaming.mk._flat_ctor", "Lean.Meta.MVarRenaming.isEmpty",
     "Lean.Meta.MVarRenaming.find?", "Lean.Meta.MVarRenaming.find!", "Lean.Meta.MVarRenaming.insert"),
    ("Lean/Meta/Tactic/FVarSubst",
     "Lean.Meta.FVarSubst", "Lean.Meta.FVarSubst.mk", "Lean.Meta.FVarSubst.rec",
     "Lean.Meta.FVarSubst.insert", "Lean.Meta.FVarSubst.get", "Lean.Meta.FVarSubst.apply",
     "Lean.Meta.FVarSubst.append", "Lean.LocalDecl.applyFVarSubst", "--bodies",
     "Lean.Meta.FVarSubst.recOn", "Lean.Meta.FVarSubst.casesOn", "Lean.Meta.FVarSubst.map",
     "Lean.Meta.FVarSubst.mk._flat_ctor", "Lean.Meta.FVarSubst.map._default",
     "Lean.Meta.instInhabitedFVarSubst.default", "Lean.Meta.instInhabitedFVarSubst",
     "Lean.Meta.FVarSubst.empty", "Lean.Meta.FVarSubst.isEmpty", "Lean.Meta.FVarSubst.contains",
     "Lean.Meta.FVarSubst.erase", "Lean.Meta.FVarSubst.find?", "Lean.Meta.FVarSubst.domain",
     "Lean.Meta.FVarSubst.any", "Lean.Expr.applyFVarSubst"),
    ("Init/Data/Float/Model/Unpacked/Basic",
     "Float.Model.UnpackedFloat", "Float.Model.UnpackedFloat.infinity",
     "Float.Model.UnpackedFloat.notANumber", "Float.Model.UnpackedFloat.zero",
     "Float.Model.UnpackedFloat.finite", "Float.Model.UnpackedFloat.rec",
     "Float.Model.UnpackedFloat.recOn", "Float.Model.UnpackedFloat.casesOn",
     "Float.Model.instReprUnpackedFloat.repr", "Float.Model.instBEqUnpackedFloat.beq", "--bodies",
     "Float.Model.instReprUnpackedFloat", "Float.Model.instBEqUnpackedFloat"),
    ("Init/Data/Float/Model/Unpacked/Sign",
     "Float.Model.UnpackedFloat.Sign", "Float.Model.UnpackedFloat.Sign.negative",
     "Float.Model.UnpackedFloat.Sign.positive", "Float.Model.UnpackedFloat.Sign.rec",
     "Float.Model.UnpackedFloat.Sign.recOn", "Float.Model.UnpackedFloat.Sign.casesOn",
     "Float.Model.UnpackedFloat.instReprSign.repr", "Float.Model.UnpackedFloat.instDecidableEqSign",
     "Float.Model.UnpackedFloat.Sign.instMul", "Float.Model.UnpackedFloat.Sign.instDiv",
     "Float.Model.UnpackedFloat.Sign.instNeg", "Float.Model.UnpackedFloat.Sign.instOrd",
     "Float.Model.UnpackedFloat.Sign.apply", "Float.Model.UnpackedFloat.Sign.toBitVec",
     "Float.Model.UnpackedFloat.Sign.ofBitVec", "--bodies", "Float.Model.UnpackedFloat.instReprSign"),
    ("Init/Data/Float/Model/Unpacked/Operations/Sign",
     "Float.Model.UnpackedFloat.neg", "Float.Model.UnpackedFloat.abs"),
    ("Init/Data/Float/Model/Format/Valid",
     "Float.Model.Format.Valid", "Float.Model.Format.Valid.mk", "Float.Model.Format.Valid.rec",
     "Float.Model.Format.Valid.recOn", "Float.Model.Format.Valid.casesOn",
     "Float.Model.Format.Valid.eq_packedNaN", "--bodies", "Float.Model.Format.Valid.mk._flat_ctor"),
    ("Init/Data/String/ToSlice", "String.ToSlice", "--bodies", "String.ToSlice.toSlice",
     "String.instToSlice", "String.instToSliceSlice"),
    ("Init/Data/String/Stream", "instStreamRawChar"),
    ("Lean/Data/LBool", "--names", "Lean.LBool", "Lean.instBEqLBool.beq", "Lean.LBool.neg",
     "Lean.LBool.and", "Lean.LBool.toString", "Lean.Bool.toLBool", "--bodies",
     *size_bodies("Lean.LBool", "false true undef"),
     "Lean.instBEqLBool", "Lean.LBool.instToString", "Lean.toLBoolM",
     *("Lean.LBool." + s for s in ("ctorIdx", "ctorIdx._impl", "ctorElimType", "ctorElim",
                                  "false.elim", "true.elim", "undef.elim",
                                  "noConfusionType", "noConfusion"))),
    ("Init/Data/Hashable", "instHashableBool", "instHashablePEmpty", "instHashablePUnit",
     "instHashableOption", "instHashableInt", "--levels", "instHashableProd", "--bodies",
     "instHashableNat", "instHashableList", "instHashableArray", "instHashableUInt8",
     "instHashableUInt16", "instHashableUInt32", "instHashableUInt64", "instHashableUSize",
     "instHashableFin", "instHashableChar", "instHashable", "hash64"),
    ("Std/Http/Internal/Encode", "Std.Http.Internal.Encode", "Std.Http.Internal.Encode.encode",
     "--bodies", "Std.Http.Internal.instEncodeV11Version"),
    ("Std/Http/Data/Body/Basic", "Std.Http.Body", "Std.Http.Body.ToByteArray",
     "Std.Http.Body.FromByteArray", "Std.Http.Body.instFromByteArrayString", "--bodies",
     "Std.Http.Body.recv", "Std.Http.Body.close", "Std.Http.Body.isClosed",
     "Std.Http.Body.recvSelector", "Std.Http.Body.tryRecv", "Std.Http.Body.getKnownSize",
     "Std.Http.Body.setKnownSize", "Std.Http.Body.ToByteArray.toByteArray",
     "Std.Http.Body.instToByteArrayByteArray", "Std.Http.Body.instToByteArrayString",
     "Std.Http.Body.FromByteArray.fromByteArray", "Std.Http.Body.instFromByteArrayByteArray"),
    ("Std/Http/Data/Body/Any", "Std.Http.Body.Any", "--bodies", "Std.Http.Body.Any.ofBody",
     "Std.Http.Body.Any.ofReplayableBody", "Std.Http.Body.instAny"),
    ("Lean/Data/LOption", "Lean.LOption", "Lean.instBEqLOption.beq", "Lean.instBEqLOption",
     "Lean.instToStringLOption", "Lean.LOption.toOption", "Lean.Option.toLOption", "--bodies",
     "Lean.toLOptionM"),
    ("Init/Data/Range/Polymorphic/Stream", "--bodies",
     "Std.PRange.instToStreamRccIterIteratorOfUpwardEnumerable",
     "Std.PRange.instToStreamRcoIterIteratorOfUpwardEnumerable",
     "Std.PRange.instToStreamRciIterIteratorOfUpwardEnumerable",
     "Std.PRange.instToStreamRocIterIteratorOfUpwardEnumerable",
     "Std.PRange.instToStreamRooIterIteratorOfUpwardEnumerable",
     "Std.PRange.instToStreamRoiIterIteratorOfUpwardEnumerableOfLeast?",
     "Std.PRange.instToStreamRicIterIteratorOfUpwardEnumerableOfLeast?",
     "Std.PRange.instToStreamRioIterIteratorOfUpwardEnumerableOfLeast?",
     "Std.PRange.instToStreamRiiIterIteratorOfUpwardEnumerableOfLeast?"),
    ("Init/Data/Float/Model/Unpacked/Operations/MinMax",
     "Float.Model.UnpackedFloat.minimum", "Float.Model.UnpackedFloat.minimumNumber",
     "Float.Model.UnpackedFloat.maximum", "Float.Model.UnpackedFloat.maximumNumber"),
    ("Std/Sync/Basic", "Std.AtomicT"),
    ("Lean/Data/NameMap/AdditionalOperations", "Lean.NameMap.filterMap"),
    ("Lean/Meta/Tactic/Simp/Arith", "Lean.Meta.Simp.Arith.parentIsTarget"),
    ("Lean/Meta/Sym/DSimp/Result", "Lean.Meta.Sym.DSimp.Result.markAsDone",
     "Lean.Meta.Sym.DSimp.Result.getResultExpr"),
    ("Std/Http/Server/Handler", "Std.Http.Server.Handler", "Std.Http.Server.Handler.mk",
     *members("Std.Http.Server.Handler", "ResponseBody responseBodyInstance onRequest onFailure onContinue"),
     "Std.Http.Server.StatelessHandler", "Std.Http.Server.StatelessHandler.mk", "--bodies",
     *members("Std.Http.Server.Handler", "ofFn ofFns withFailure withContinue")),
    ("Std/Http/Data/Body/Replayable", "Std.Http.Body.Replayable"),
    ("Std/Tactic/BVDecide/LRAT/Checker", "Std.Tactic.BVDecide.LRAT.check",
     "Std.Tactic.BVDecide.LRAT.check_sound"),
    ("Std/Tactic/BVDecide/Syntax",
     "Lean.Elab.Tactic.BVDecide.BVDecideConfig",
     "Lean.Elab.Tactic.BVDecide.BVDecideConfig.timeout._default",
     "Lean.Elab.Tactic.BVDecide.BVDecideConfig.needsIncremental"),
    ("Lean/Elab/Config",
     "Lean.Elab.Term.setElabConfig"),
    ("Lean/Elab/MatchAltView", "--names", "--all"),
    ("Std/Http/Protocol/H1/Config",
     "Std.Http.Protocol.H1.Config",
     "Std.Http.Protocol.H1.Config.maxBodySize._default",
     "Std.Http.Protocol.H1.Config.agentName._default"),
    ("Lean/Data/PPContext",
     "Lean.PPContext", "Lean.PPContext.mctx._default", "Lean.PPContext.opts._default"),
    ("Std/Async/IO", "Std.Async.IO.AsyncRead", "Std.Async.IO.AsyncWrite", "Std.Async.IO.AsyncStream"),
    ("Std/Time/Zoned/Database", "--bodies", "Std.Time.Database.defaultGetZoneRules",
     "Std.Time.Database.defaultGetLocalZoneRules"),
    ("Lean/Meta/Tactic/Grind/Arith/CommRing/RingId",
     "Lean.Meta.Grind.Arith.CommRing.getCommRingId?", "Lean.Meta.Grind.Arith.CommRing.getNonCommRingId?",
     "Lean.Meta.Grind.Arith.CommRing.getCommSemiringId?", "Lean.Meta.Grind.Arith.CommRing.getNonCommSemiringId?"),
    ("Lean/Data/Json/Stream", "Lean.IO.FS.Stream.readUTF8", "Lean.IO.FS.Stream.readJson", "--bodies",
     "Lean.IO.FS.Stream.writeJson"),
    ("Lean/Meta/Sym/Simp/Reduce", "Lean.Meta.Sym.Simp.beta", "Lean.Meta.Sym.Simp.zeta",
     "Lean.Meta.Sym.Simp.reduceProj"),
    ("Lean/Meta/Tactic/Grind/Solve", "Lean.Meta.Grind.solve"),
    ("Lean/Compiler/LCNF/OtherDecl", "--defeq", "Lean.Compiler.LCNF.getOtherDeclType"),
    ("Lean/Meta/Inductive", "--defeq", "Lean.Meta.compatibleCtors"),
    ("Lean/Meta/Sym/InstantiateMVarsS", "--bodies",
     "Lean.Meta.Sym.instantiateMVarsS", "Lean.Meta.Sym.instantiateMVarsIfMVarAppS"),
    ("Lean/Meta/Match/Value", "--bodies", "Lean.Meta.isMatchValue"),
    ("Lean/Meta/Tactic/Grind/Order/StructId", "--bodies", "Lean.Meta.Grind.Order.getStructId?"),
    ("Lean/Meta/MonadSimp", "Lean.Meta.MonadSimp.Result", "Lean.Meta.MonadSimp",
     "Lean.Meta.MonadSimp.withNewLemmas", "Lean.Meta.MonadSimp.dsimp", "Lean.Meta.MonadSimp.simp"),
    ("Lean/Meta/Sym/Simp/Debug", "--defeq", "Lean.Meta.Sym.mkSimprocFor",
     "--bodies", "Lean.Meta.Sym.mkMethods", "Lean.Meta.Sym.simpGoalUsing"),
    ("Lean/Meta/Tactic/Grind/ProofUtil", "--defeq", "Lean.Meta.Grind.mkLetOfMap"),
    ("Lean/Meta/Tactic/Grind/Arith/CommRing/Reify", "--bodies",
     "Lean.Meta.Grind.Arith.CommRing.reify?", "Lean.Meta.Grind.Arith.CommRing.ncreify?",
     "Lean.Meta.Grind.Arith.CommRing.sreify?", "Lean.Meta.Grind.Arith.CommRing.ncsreify?"),
    ("Init/Data/Float/Model/Unpacked/Operations/Add", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.add"),
    ("Init/Data/Float/Model/Unpacked/Operations/Compare", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.compare", "--signatures", "Float.Model.UnpackedFloat.le",
     "Float.Model.UnpackedFloat.lt", "Float.Model.UnpackedFloat.beq"),
    ("Init/Data/Float/Model/Unpacked/Operations/Fma", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.fma"),
    ("Init/Data/Float/Model/Unpacked/Operations/Mul", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.mul"),
    ("Init/Data/Float/Model/Unpacked/Operations/Status", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.isFinite", "Float.Model.UnpackedFloat.isInf",
     "Float.Model.UnpackedFloat.isNaN"),
    ("Init/Data/Float/Model/Unpacked/Operations/Sub", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.sub"),
    ("Init/Data/Float/Model/Unpacked/Operations/Div", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.div", "--signatures", "Float.Model.UnpackedFloat.divCore",
     "Float.Model.UnpackedFloat.accuracyOfFraction"),
    ("Init/Data/Float/Model/Unpacked/Operations/Sqrt", "--cases", "Float.Model.UnpackedFloat",
     "Float.Model.UnpackedFloat.sqrt", "--signatures", "Float.Model.UnpackedFloat.sqrtCore"),
    ("Init/Data/Float/Model/Unpacked/Round",
     "Float.Model.UnpackedFloat.Accuracy", "Float.Model.UnpackedFloat.Accuracy.exact",
     "Float.Model.UnpackedFloat.Accuracy.inexact", "Float.Model.UnpackedFloat.Accuracy.rec",
     "Float.Model.UnpackedFloat.Accuracy.roundToNearestEven",
     "Float.Model.UnpackedFloat.ExtendedMantissa", "Float.Model.UnpackedFloat.ExtendedMantissa.mk",
     "Float.Model.UnpackedFloat.ExtendedMantissa.rec", "Float.Model.UnpackedFloat.ExtendedMantissa.accuracy",
     "Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy",
     "Float.Model.UnpackedFloat.ExtendedMantissa.shiftRightOne", "Float.Model.UnpackedFloat.shiftToExponent",
     "Float.Model.UnpackedFloat.shiftToTargetExponent", "Float.Model.UnpackedFloat.roundWithAccuracy",
     "Float.Model.UnpackedFloat.decreaseExponent", "Float.Model.UnpackedFloat.round",
     "Float.Model.UnpackedFloat.normalize", "--bodies",
     *construction_names("Float.Model.UnpackedFloat.ExtendedMantissa"),
     "Float.Model.UnpackedFloat.Accuracy.recOn", "Float.Model.UnpackedFloat.Accuracy.casesOn",
     "Float.Model.UnpackedFloat.Accuracy.ctorIdx", "Float.Model.UnpackedFloat.Accuracy.ctorElimType",
     "Float.Model.UnpackedFloat.Accuracy.ctorElim", "Float.Model.UnpackedFloat.Accuracy.exact.elim",
     "Float.Model.UnpackedFloat.Accuracy.inexact.elim", "Float.Model.UnpackedFloat.Accuracy.noConfusionType",
     "Float.Model.UnpackedFloat.Accuracy.noConfusion", "Float.Model.UnpackedFloat.Accuracy.inexact.noConfusion",
     "Float.Model.UnpackedFloat.ExtendedMantissa.recOn", "Float.Model.UnpackedFloat.ExtendedMantissa.casesOn",
     "Float.Model.UnpackedFloat.ExtendedMantissa.mantissa", "Float.Model.UnpackedFloat.ExtendedMantissa.roundBit",
     "Float.Model.UnpackedFloat.ExtendedMantissa.stickyBit", "Float.Model.UnpackedFloat.ExtendedMantissa.mk._flat_ctor",
     "Float.Model.UnpackedFloat.ExtendedMantissa.roundedMantissa",
     "Float.Model.UnpackedFloat.ExtendedMantissa.instHShiftRightNat"),
    ("Lean/Elab/Tactic/Meta", "Lean.Elab.runTactic"),
    ("Lean/Meta/Tactic/Grind/Finish", "Lean.Meta.Grind.Action.mkFinish", "--bodies",
     "Lean.Meta.Grind.Action.maxIterationsDefault"),
    ("Lean/Meta/Sym/Arith/VarRename",
     "Lean.Grind.CommRing.Power.renameVars", "Lean.Grind.CommRing.Mon.renameVars",
     "Lean.Grind.CommRing.Poly.renameVars", "Lean.Grind.CommRing.Expr.renameVars",
     "Lean.Grind.CommRing.Mon.collectVars", "Lean.Grind.CommRing.Poly.collectVars",
     "Lean.Grind.CommRing.Expr.collectVars", "--bodies", "Lean.Grind.CommRing.Power.collectVars"),
    ("Lean/Meta/Tactic/Grind/AC/VarRename", "Lean.Grind.AC.Seq.renameVars",
     "Lean.Grind.AC.Expr.renameVars", "Lean.Grind.AC.Seq.collectVars", "Lean.Grind.AC.Expr.collectVars"),
    ("Lean/Meta/Tactic/Grind/Arith/Cutsat/VarRename", "Int.Internal.Linear.Poly.renameVars",
     "Int.Internal.Linear.Expr.renameVars", "Int.Internal.Linear.Poly.collectVars", "Int.Internal.Linear.Expr.collectVars"),
    ("Lean/Meta/Tactic/Grind/Arith/Linear/VarRename", "Lean.Grind.Linarith.Poly.renameVars",
     "Lean.Grind.Linarith.Expr.renameVars", "Lean.Grind.Linarith.Poly.collectVars", "Lean.Grind.Linarith.Expr.collectVars"),
    ("Std/Time/Zoned", "Std.Time.PlainDateTime.now", "--bodies",
     "Std.Time.PlainDate.now", "Std.Time.PlainTime.now", "Std.Time.DateTime.now",
     "Std.Time.DateTime.nowAt", "Std.Time.DateTime.ofLocalDate", "Std.Time.DateTime.ofLocalDateWithZone",
     "Std.Time.DateTime.toPlainDate", "Std.Time.DateTime.toPlainTime", "Std.Time.DateTime.of",
     "Std.Time.PlainDateTime.toTimestamp", "Std.Time.PlainDateTime.toTimestampWithZone",
     "Std.Time.PlainDate.toTimestamp", "Std.Time.PlainDate.toTimestampWithZone"),
    ("Init/Data/Float/Model/Unpacked/Operations/ToNat", "--defeq",
     "Float.Model.UnpackedFloat.roundToInt", "--signatures", "Float.Model.UnpackedFloat.toInt",
     "Float.Model.UnpackedFloat.toUInt8", "Float.Model.UnpackedFloat.toUInt16",
     "Float.Model.UnpackedFloat.toUInt32", "Float.Model.UnpackedFloat.toUInt64",
     "Float.Model.UnpackedFloat.toUSize", "Float.Model.UnpackedFloat.toInt8",
     "Float.Model.UnpackedFloat.toInt16", "Float.Model.UnpackedFloat.toInt32",
     "Float.Model.UnpackedFloat.toInt64", "Float.Model.UnpackedFloat.toISize"),
    ("Lean/Meta/PPBinder", "--defeq", "Lean.LocalDecl.ppAsBinder", "--signatures",
     "Lean.FVarId.ppAsBinder"),
    ("Lean/Meta/Sym/DSimp/Reduce", "Lean.Meta.Sym.DSimp.unfold", "--bodies", "Lean.Meta.Sym.DSimp.beta",
     "Lean.Meta.Sym.DSimp.zetaDelta", "Lean.Meta.Sym.DSimp.zetaDeltaAll", "Lean.Meta.Sym.DSimp.zeta",
     "Lean.Meta.Sym.DSimp.dsimpProj", "Lean.Meta.Sym.DSimp.dsimpMatch"),
    ("Lean/Meta/Sym/IsClass", "--bodies", "Lean.Meta.Sym.isClass?"),
    ("Lean/Meta/Sym/Reduce", "Lean.Meta.Sym.reduceBeta?", "Lean.Meta.Sym.reduceZeta?",
     "Lean.Meta.Sym.reduceZetaDelta?", "Lean.Meta.Sym.reduceProjApp?", "Lean.Meta.Sym.reduceMatcherApp?"),
    ("Lean/Meta/Tactic/BVDecide/Main", "Lean.Meta.Tactic.BVDecide.Result",
     "Lean.Meta.Tactic.BVDecide.bvDecide", "Lean.Meta.Tactic.BVDecide.bvDecide'"),
    ("Lean/Util/Sorry", "Lean.Expr.isSyntheticSorry", "Lean.Expr.isNonSyntheticSorry",
     "Lean.Expr.hasSorry", "Lean.Expr.hasSyntheticSorry", "Lean.Expr.hasNonSyntheticSorry",
     "Lean.Declaration.hasSorry", "Lean.Declaration.hasSyntheticSorry",
     "Lean.Declaration.hasNonSyntheticSorry", "--bodies", "Lean.Expr.isSorry"),
    ("Init/Data/Ord/Vector", "--names", "--all"),
    ("Init/Data/Float/Model/Unpacked/Operations/OfNat", "--names", "--bodies", "--all"),
    ("Init/Data/List/Int/Prod", "--names", "--convert", "--all", "--signatures"),
    ("Init/Data/String/Lemmas/Length", "--names", "--convert", "--all", "--signatures"),
    ("Init/Data/Vector/Int", "--names", "--convert", "--all", "--signatures"),
    ("Init/Data/ToString/Extra", "--names", "--all"),
    ("Init/Syntax", "--names", "--all"),
    ("Lean/Compiler/IR/ToIRType", "--names", "--all"),
    ("Lean/Data/Html/Spec", "--names", "--all"),
    ("Lean/Elab/PreDefinition/Structural/Preprocess", "--names", "--all"),
    ("Lean/Elab/PreDefinition/WF/FloatRecApp", "--names", "--all"),
    ("Init/Data/Ord/String", "--names", "--all"),
    ("Init/Data/Ord/BitVec", "--names", "--all"),
    ("Init/Data/Ord/UInt", "--names", "--all"),
    ("Init/Data/Ord/SInt", "--names", "--all"),
    ("Lean/Meta/Tactic/Simp/BuiltinSimprocs/Util", "--names", "--all"),
    ("Std/Http/Data/Method", "--names", "--all", "--bodies", *http_enum_bodies("Method")),
    ("Lean/Meta/Tactic/Grind/Order/Util", "--names", "--all", "--bodies",
     *members("Lean.Meta.Grind.Order", "instDecidableLEWeight instDecidableLEWeight._proof_1 "
              "instDecidableLTWeight")),
    ("Init/Data/LawfulHashable", "--names-instances", "--all"),
    ("Std/WP/EPostSlot", "--names-instances", "--levels", "--all"),
    # Both equation matchers (.match_1) still need public wrappers.
    ("Init/Data/Zero", "--names-instances",
     *(name + suffix for name in ("npowRec", "nsmulRec")
       for suffix in ("", "._f", "._sunfold", "._unsafe_rec")),
     "--bodies", "Zero.toOfNat0", "Zero.ofOfNat0", "One.toOfNat1", "One.ofOfNat1"),
    # instToFormatProd.match_1 is still absent from the public interface.
    ("Init/Data/Format/Instances", "--names-instances", "List.format", "Option.format",
     "instToFormatArray", "--levels", "instToFormatProd", "--bodies", "String.toFormat",
     "instToFormatOfToString", "instToFormatList", "instToFormatOption", "instToFormatRaw"),
    ("Init/Data/Int/Package", "--names-instances", "--all"),
    ("Init/Data/UInt/Package", "--names-instances", "--all"),
    ("Init/Data/SInt/Package", "--names-instances", "--private-only"),
    ("Lean/Elab/Tactic/Grind/Anchor", "--names", "--all"),
    ("Init/Control/Lawful/MonadLift/Basic", "--names-instances", "--all", "--bodies",
     *(name for owner in ("LawfulMonadLift", "LawfulMonadLiftT")
       for name in members(owner, "casesOn recOn mk._flat_ctor monadLift_pure monadLift_bind"))),
    ("Init/Control/Reader", "--names-instances", "ReaderT.orElse", "ReaderT.failure", "ReaderM",
     "--levels", "ReaderT.instAlternativeOfMonad", "instMonadControlReaderT",
     "ReaderT.tryFinally", "instMonadAttachReaderTOfMonad",
     "--bodies", "ReaderT.orElse", "ReaderT.failure", "ReaderM"),
    ("Std/Data/Iterators/Lemmas/Producers/Monadic/Empty", "--names",
     *(f"Std.IterM.{op}_empty" for op in
       ("step", "toList", "toListRev", "toArray", "forIn", "foldM", "fold", "drain")),
     "--bodies", "Std.IterM.step_empty"),
    ("Std/Data/Iterators/Lemmas/Producers/Empty", "--names", "--levels", "--all",
     "--bodies", "Std.Iter.toIterM_empty"),
]

def report(path):
    # Membership in the regression suite is distinct from a fresh build.
    from collections import Counter
    import re

    selected = {f for f, *_ in files}
    assert len(selected) == len(files), "duplicate stock module"
    rows, errors = {}, Counter()
    for line in Path(path).read_text().splitlines():
        name, status, *detail = line.split("\t")
        if status == "error":
            message = re.sub(r"^\d+:\d+: ", "", detail[0]).split(" near ")[0]
            errors[message] += 1
            rows[name] = None
        else:
            rows[name] = int(status)
    missing = sorted(f for f in selected if rows.get(f) is None)
    if missing:
        sys.exit(f"Stock modules missing or no longer parsed: {missing}")
    print("| Package | Sources | Parsed | Parsed with declarations | In build suite |")
    print("| --- | ---: | ---: | ---: | ---: |")
    for package in ("Init", "Std", "Lean", "Total"):
        group = [f for f in rows if package == "Total" or f.split("/")[0] == package]
        parsed = sum(rows[f] is not None for f in group)
        active = sum(bool(rows[f]) for f in group)
        count = len(selected.intersection(group))
        print(f"| {package} | {len(group)} | {parsed} ({parsed/len(group):.1%}) | {active} | {count} |")
    print("\nMost frequent first parser errors\n")
    for message, count in errors.most_common(8):
        print(f"- {count} files with `{message}`")


if "--coverage" in options:
    report(options[options.index("--coverage") + 1])
    sys.exit(0)


def header_rows(jobs, mode):
    headers = (options[options.index("--headers") + 1] if "--headers" in options else
               Path(checker).parent.parent / "tools/check_headers.exe")
    return check_output([headers, str(jobs), root, mode], text=True).splitlines()


def batches(entries, size, jobs):
    if size == 1:
        return [[entry] for entry in entries]

    # Only siblings may share a build. If A transitively imports B, then
    # adding B's source would shadow the installed dependency of A.
    graph = {}
    for line in header_rows(jobs, "--imports"):
        name, *parents = line.split("\t")
        graph[name] = parents

    def closure(name):
        seen = set()
        todo = [name]
        while todo:
            path = todo.pop()
            if path not in seen:
                seen.add(path)
                todo.extend(graph[path])
        return seen

    # Start with the largest dependency trees. Prefer candidates that
    # reuse many imports and add few new ones to the current build.
    pending = {entry[0]: entry for entry in entries}
    if len(pending) != len(entries):
        sys.exit("duplicate stock module")
    deps = {name: closure(name) for name in pending}
    # Init is an implicit dependency in the project loader. Only an
    # explicit source root builds it instead of loading installed Init.
    result = [[pending.pop("Init")]] if "Init" in pending else []
    while pending:
        name = max(pending, key=lambda n: len(deps[n]))
        group = [pending.pop(name)]
        imports = set(deps[name])
        while len(group) < size:
            choices = (n for n in pending if n not in imports and
                       all(item[0] not in deps[n] for item in group))
            best = max(choices, key=lambda n: (len(imports & deps[n]), -len(deps[n])), default=None)
            if best is None or not imports.intersection(deps[best]):
                break
            group.append(pending.pop(best))
            imports.update(deps[best])
        result.append(group)
    return result


def prepare_comparison(folder, env):
    # Compile once per suite. Each comparison still runs in a separate
    # Lean process, with the generated source and imports isolated.
    base = Path(folder).resolve()
    source = base / "LeanoxStockComparison.lean"
    source.write_bytes(Path(__file__).with_name("Stock.lean").read_bytes())
    run(["lean", "-R", base, "-o", source.with_suffix(".olean"), source], env=env, check=True)
    driver = base / "Run.lean"
    driver.write_text("import LeanoxStockComparison\n", encoding="utf-8")
    search = str(base)
    if env.get("LEAN_PATH"):
        search += os.pathsep + env["LEAN_PATH"]
    return driver, dict(env, LEAN_PATH=search)


def check_batch(group, env, comparison):
    # Keep diagnostics together across parallel builds. A failed build
    # invalidates the entire group. Report comparison errors individually.
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as log, tempfile.TemporaryDirectory() as temp:
        def execute(args, *, environment=env):
            run(args, check=True, env=environment, stdout=log, stderr=STDOUT)

        base, out = Path(temp) / "src", Path(temp) / "out"
        for path, *_ in group:
            source = base / (path + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes((root / "src/lean" / (path + ".lean")).read_bytes())
        if len(group) > 1:
            # The empty root drives discovery. The oracle still replays
            # each named module in a fresh environment of its own imports.
            source = base / "StockBatch.lean"
            imports = "".join("import " + item[0].replace("/", ".") + "\n" for item in group)
            source.write_text("module\nprelude\n" + imports, encoding="utf-8")

        errors = {}
        try:
            execute([checker, "build", "--oracle", "-R", base, "-I", lib, "-o", out, source])
        except CalledProcessError as exc:
            print(exc, file=log, flush=True)
            errors = {item[0]: "build failed" for item in group}
        else:
            for path, *names in group:
                try:
                    compare(path, names, out / (path + ".olean"), execute, comparison)
                except CalledProcessError as exc:
                    errors[path] = str(exc)
        log.seek(0)
        return group, log.read(), errors


def compare(path, names, out, execute, comparison):
    if names[0] in ("--names", "--aliases", "--names-instances"):
        execute([extensions, names.pop(0), out, lib / (path + ".olean")])
        if not names:
            return
    if names[0] in ("--defeq", "--defeq-family", "--helper", "--cases", "--convert", "--option-callback"):
        names.insert(1, path.replace("/", "."))
    driver, environment = comparison
    execute(["lean", "--run", driver, out, lib / (path + ".olean"), *names], environment=environment)


def option(name, default):
    return int(options[options.index(name) + 1]) if name in options else default


selected = files if "--full" in options else files[:34]
workers = option("--workers", 1)
jobs = option("--jobs", os.cpu_count() or 1)
if jobs < 1 or workers < 1:
    sys.exit("jobs and workers must be positive")
for key in ("LEANOX_MAX_DOMAINS", "LEAN_NUM_THREADS"):
    if key in os.environ:
        jobs = min(jobs, int(os.environ[key]))
if jobs < 1:
    sys.exit("domain and thread limits must be positive")
size = option("--batch-size", 1)
if size < 1:
    sys.exit("batch size must be positive")
if "--facades" in options:
    if "--full" in options:
        sys.exit("choose either --full or --facades")
    covered = {path for path, *_ in files}
    selected = [(path, "--names", "--facade")
                for path in header_rows(jobs, "--facades") if path not in covered]
    if not selected:
        sys.exit("no additional declaration-free sources in scan")
if "--module" in options:
    requested = set()
    for i, arg in enumerate(options):
        if arg != "--module":
            continue
        if i + 1 == len(options) or options[i + 1].startswith("--"):
            sys.exit("expected a module after --module")
        requested.add(options[i + 1].replace(".", "/"))
    by_module = {entry[0]: entry for entry in selected}
    missing = requested - by_module.keys()
    if missing:
        sys.exit("modules outside selected suite: " + ", ".join(sorted(missing)))
    selected = [entry for entry in selected if entry[0] in requested]
groups = batches(selected, size, jobs)
if "--shard" in options:
    # Partition *after* grouping so the hosts can have different budgets.
    # Interleave the largest builds across hosts. Fingerprint the entire
    # ordered plan so logs from incompatible splits are easy to spot.
    try:
        rank, count = map(int, options[options.index("--shard") + 1].split("/"))
    except (IndexError, ValueError):
        sys.exit("expected --shard INDEX/COUNT")
    if not 1 <= rank <= count <= len(groups):
        sys.exit(f"expected 1 <= shard index <= count <= {len(groups)} builds")
    digest = sha256(repr(groups).encode()).hexdigest()
    groups = groups[rank - 1::count]
    selected = [entry for group in groups for entry in group]
    print(f"Shard {rank}/{count}, {len(groups)} builds, {len(selected)} modules, plan {digest}",
          file=sys.stderr, flush=True)
if "--plan" in options:
    for group in groups:
        print("\t".join(entry[0] for entry in group))
    sys.exit(0)

workers = min(workers, jobs, len(groups))
limit = str(jobs // workers)
env = dict(os.environ, LEANOX_MAX_DOMAINS=limit, LEAN_NUM_THREADS=limit)
failures = []
index = 0
with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=workers) as pool:
    comparison = prepare_comparison(folder, env)
    results = [pool.submit(check_batch, group, env, comparison) for group in groups]
    for result in as_completed(results):
        group, log, errors = result.result()
        print(log, end="")
        for path, *_ in group:
            index += 1
            if path in errors:
                failures.append(path)
                print(errors[path])
            print(f"[{index}/{len(selected)}] {path} {'FAILED' if path in errors else 'passed'}", flush=True)
if failures:
    sys.exit("Failed stock modules: " + ", ".join(sorted(failures)))
