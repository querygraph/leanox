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

/* A raw word of a mixed block, by its index among all fields. */
int64_t leanox_get_word(value v, intnat i) { return ((int64_t *)v)[i]; }
value leanox_get_word_byte(value v, value i) { return caml_copy_int64(((int64_t *)v)[Long_val(i)]); }
value leanox_set_word(value v, intnat i, int64_t w) { ((int64_t *)v)[i] = w; return Val_unit; }
value leanox_set_word_byte(value v, value i, value w) {
  ((int64_t *)v)[Long_val(i)] = Int64_val(w); return Val_unit;
}

/* Scalars of WIDTH bytes (1, 2, 4 or 8) at byte AT of a block: Lean packs
   small scalars into its scalar words by byte offset. Little-endian, as
   Lean's own layout of the scalar area. */
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "Lean_obj packs scalars little-endian"
#endif
#include <string.h>
int64_t leanox_get_bytes(value v, intnat at, intnat width) {
  uint64_t w = 0; memcpy(&w, (char *)v + at, width); return (int64_t)w;
}
value leanox_get_bytes_byte(value v, value at, value width) {
  return caml_copy_int64(leanox_get_bytes(v, Long_val(at), Long_val(width)));
}
value leanox_set_bytes(value v, intnat at, intnat width, int64_t w) {
  memcpy((char *)v + at, &w, width); return Val_unit;
}
value leanox_set_bytes_byte(value v, value at, value width, value w) {
  return leanox_set_bytes(v, Long_val(at), Long_val(width), Int64_val(w));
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
