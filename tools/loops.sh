#!/bin/sh
set -efu
# Extend the frozen standalone prelude in emission order, so only the
# additional declarations and graph nodes need to be stored.
if [ "${1-}" = "--ranges" ]; then
  shift
  set -- "Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad" Std.Legacy.Range.mk Nat.zero_lt_one "$@"
fi
exec sh "$(dirname "$0")/prelude.sh" ForIn.forIn ForInStep.yield ForInStep.done \
  "instForInOfForIn'" "List.instForIn'InferInstanceMembershipOfMonad" \
  "Array.instForIn'InferInstanceMembershipOfMonad" "Option.instForIn'InferInstanceMembershipOfMonad" "$@"
