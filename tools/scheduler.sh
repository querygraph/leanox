#!/bin/sh
set -eu
# The scheduler proof uses standard library division and list theorems
# with two axioms in their dependency closure. Keep this opt-in.
exec sh "$(dirname "$0")/prelude.sh" \
  Nat.div_add_mod Nat.mod_lt Nat.mul_add_div Nat.div_eq_of_lt \
  Nat.mul_add_mod_self_left Nat.mod_eq_of_lt List.all_append \
  Nat.lt_min Nat.lt_sub_of_add_lt Nat.add_lt_of_lt_sub Nat.mul_div_le \
  Nat.div_le_div_right Nat.lt_succ_of_le Nat.le_of_lt_succ \
  Nat.min_le_left Nat.min_le_right Nat.sub_lt_left_of_lt_add Nat.add_sub_of_le Nat.min Eq.mp
