#!/bin/sh
set -eu
# The universe proof's Init lemmas depend on propext. Keep them
# separate from the axiom-free default environment.
exec sh "$(dirname "$0")/prelude.sh" \
  Nat.max Nat.le_max_left Nat.le_max_right Nat.max_eq_right Nat.max_eq_left \
  Nat.zero_le Nat.le_refl Nat.le_of_lt Nat.le_of_not_lt Nat.add_le_add_left \
  Nat.one_le_iff_ne_zero Nat.zero_max Nat.max_self Bool.or_eq_true Or.elim Nat.add_left_cancel
