/* Constructors of a shape known only at run time, laid out as compiled
   code lays them out (see lean_obj.ml): a block whose tag is Lean's
   constructor index, OBJECTS scanned fields, then WORDS raw 64-bit words
   the collector skips (an OxCaml mixed block). */
#include <stdint.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>

value leanox_alloc_ctor(value tag, value objects, value words) {
  mlsize_t n = Long_val(objects), k = Long_val(words), size = n + k;
  value v;
  if (k == 0) {
    v = caml_alloc(size, Long_val(tag));
    for (mlsize_t i = 0; i < n; i++) Field(v, i) = Val_unit;
    return v;
  }
  /* The reserved header bits hold the scannable prefix plus one. */
  if (size <= Max_young_wosize)
    v = caml_alloc_small_with_reserved(size, Long_val(tag), n + 1);
  else
    v = caml_alloc_with_reserved(size, Long_val(tag), n + 1);
  for (mlsize_t i = 0; i < n; i++) Field(v, i) = Val_unit;
  for (mlsize_t i = n; i < size; i++) ((uint64_t *)v)[i] = 0;
  return v;
}

/* A constructor's identity: its last raw word, 0 until claimed. Claiming
   stores A by compare-and-set and returns the identity that won. */
intnat leanox_claim_id(value v, intnat a) {
  int64_t *w = &((int64_t *)v)[Wosize_val(v) - 1], expected = 0;
  if (__atomic_compare_exchange_n(w, &expected, (int64_t)a, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
    return a;
  return (intnat)expected;
}
value leanox_claim_id_byte(value v, value a) { return Val_long(leanox_claim_id(v, Long_val(a))); }
intnat leanox_get_id(value v) {
  return (intnat)__atomic_load_n(&((int64_t *)v)[Wosize_val(v) - 1], __ATOMIC_ACQUIRE);
}
value leanox_get_id_byte(value v) { return Val_long(leanox_get_id(v)); }
