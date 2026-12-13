axiom assumeAnything (P : Prop) : P
theorem fromAssumption (P : Prop) : P := assumeAnything P
