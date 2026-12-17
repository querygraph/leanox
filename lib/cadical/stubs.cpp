// The OCaml handle owns its solver. While solve runs outside the runtime
// only the terminator is shared. It calls back into OCaml only during
// solve_until, on the solving thread, after re-entering the runtime.
#define CAML_NAME_SPACE
#include <caml/alloc.h>
#include <caml/callback.h>
#include <caml/custom.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/signals.h>
#include <atomic>
#include "cadical.hpp"

namespace {
using CaDiCaL::Solver;

struct Handle final : CaDiCaL::Terminator {
  std::atomic<bool> cancelled{false};
  Solver solver;
  // During solve_until: the OCaml predicate and the first exception it
  // raised, both registered roots.
  value stop = Val_unit, raised = Val_unit;
  bool asking = false;
  Handle() { solver.connect_terminator(this); }
  bool terminate() override {
    if (cancelled.load(std::memory_order_relaxed)) return true;
    if (!asking || raised != Val_unit) return raised != Val_unit;
    caml_leave_blocking_section();
    value r = caml_callback_exn(stop, Val_unit);
    bool result = Is_exception_result(r) ? (caml_modify_generational_global_root(&raised, Extract_exception(r)), true)
                                         : Bool_val(r);
    caml_enter_blocking_section();
    return result;
  }
};

Handle *&handle(value v) { return *static_cast<Handle **>(Data_custom_val(v)); }

void finalize(value v) { delete handle(v); }

const custom_operations ops = {
    "leanox.cadical", finalize, custom_compare_default, custom_hash_default,
    custom_serialize_default, custom_deserialize_default, custom_compare_ext_default,
    custom_fixed_length_default};

// Leave the C++ handler before raising in OCaml.
template <typename F> auto checked(F f) -> decltype(f()) {
  try { return f(); } catch (...) {}
  caml_failwith("CaDiCaL failed");
}
} // namespace

extern "C" value ox_sat_create(value) {
  CAMLparam0();
  CAMLlocal1(v);
  v = caml_alloc_custom_mem(&ops, sizeof(Handle *), sizeof(Handle));
  handle(v) = nullptr;
  handle(v) = checked([] { return new Handle; });
  CAMLreturn(v);
}

// No OCaml pointers (including the address of the custom block) survive
// across a blocking section except through the registered root.
extern "C" value ox_sat_solve(value v, value simplify, value rounds) {
  CAMLparam1(v);
  auto &solver = handle(v)->solver;
  const bool preprocess = Bool_val(simplify);
  const int n = Int_val(rounds);
  int result = -1;
  caml_enter_blocking_section();
  try { result = preprocess ? solver.simplify(n) : solver.solve(); } catch (...) {}
  caml_leave_blocking_section();
  if (result < 0) caml_failwith("CaDiCaL solve failed");
  CAMLreturn(Val_int(result));
}

// Lean's solveWithTerminator: ask [stop] whenever CaDiCaL polls the
// terminator, as Lean does, and re-raise anything it raised.
extern "C" value ox_sat_solve_until(value v, value stop) {
  CAMLparam2(v, stop);
  CAMLlocal1(exn);
  Handle *h = handle(v);
  h->stop = stop;
  h->raised = Val_unit;
  caml_register_generational_global_root(&h->stop);
  caml_register_generational_global_root(&h->raised);
  h->asking = true;
  int result = -1;
  caml_enter_blocking_section();
  try { result = h->solver.solve(); } catch (...) {}
  caml_leave_blocking_section();
  h->asking = false;
  exn = h->raised;
  caml_remove_generational_global_root(&h->stop);
  caml_remove_generational_global_root(&h->raised);
  h->stop = h->raised = Val_unit;
  if (exn != Val_unit) caml_raise(exn);
  if (result < 0) caml_failwith("CaDiCaL solve failed");
  CAMLreturn(Val_int(result));
}

extern "C" value ox_sat_cancel(value v, value flag) {
  handle(v)->cancelled.store(Bool_val(flag), std::memory_order_relaxed);
  return Val_unit;
}

extern "C" value ox_sat_signature(value) {
  return caml_copy_string(Solver::signature());
}

// The short calls borrow the solver for this call only. Numeric arguments
// are already signed and range checked by Ir_cadical.
#define BIND(name, params, expression)                                        \
  extern "C" value ox_sat_##name params {                                     \
    return checked([&]() -> value { return (expression); });                  \
  }
#define READ(name) BIND(name, (value v), Val_long(handle(v)->solver.name()))
#define DO(name) BIND(name, (value v), (handle(v)->solver.name(), Val_unit))
#define INT(name) BIND(name, (value v, value n), (handle(v)->solver.name(Int_val(n)), Val_unit))
#define QUERY(name) BIND(name, (value v, value n), Val_long(handle(v)->solver.name(Int_val(n))))
#define STRING(name) BIND(name, (value v, value s), Val_long(handle(v)->solver.name(String_val(s))))
#define OPTION(name) BIND(name, (value s), Val_bool(Solver::name(String_val(s))))

READ(state)
READ(status)
READ(active)
READ(vars)
READ(inconsistent)
READ(constraint_failed)
READ(lookahead)
DO(reset_assumptions)
DO(reset_constraint)
DO(terminate)
DO(conclude)
DO(statistics)
DO(resources)
INT(add)
INT(assume)
INT(constrain)
INT(resize)
INT(optimize)
INT(freeze)
INT(melt)
INT(phase)
INT(unphase)
QUERY(val)
QUERY(flip)
QUERY(flippable)
QUERY(failed)
QUERY(frozen)
QUERY(fixed)
STRING(get)
STRING(set_long_option)
STRING(configure)
STRING(is_valid_limit)
OPTION(is_valid_option)
OPTION(is_preprocessing_option)
OPTION(is_valid_long_option)
OPTION(is_valid_configuration)
BIND(set, (value v, value s, value n),
     Val_bool(handle(v)->solver.set(String_val(s), Int_val(n))))
BIND(limit, (value v, value s, value n),
     Val_bool(handle(v)->solver.limit(String_val(s), Int_val(n))))
BIND(redundant, (value v), caml_copy_int64(handle(v)->solver.redundant()))
BIND(irredundant, (value v), caml_copy_int64(handle(v)->solver.irredundant()))
BIND(usage, (value), (Solver::usage(), Val_unit))
BIND(configurations, (value), (Solver::configurations(), Val_unit))
