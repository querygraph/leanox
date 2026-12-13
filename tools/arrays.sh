#!/bin/sh
set -efu
# Only the proof needs the slice and concatenation lemmas, whose
# dependencies include Quot.sound and Classical.choice in addition to propext.
if [ "${1-}" = "--proof" ]; then
  set -- Array.map_append Array.filter_append Array.size_append \
    Array.extract_append_extract Array.extract_eq_self_iff Nat.min_eq_left Nat.max_eq_right \
    Nat.zero_le Nat.le_add_right Nat.lt_mul_div_succ
fi
exec sh "$(dirname "$0")/prelude.sh" Array.map Array.any Array.all Array.reverse Array.range \
  'List.instGetElem?NatLtLength' "$@"
