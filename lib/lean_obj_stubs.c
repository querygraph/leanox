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
/* The scannable prefix of a block: its object fields. */
intnat leanox_objects(value v) {
  reserved_t r = Reserved_val(v);
  return Is_mixed_block_reserved(r) ? (intnat)Mixed_block_scannable_wosize_reserved_native(r)
                                    : (intnat)Wosize_val(v);
}
value leanox_objects_byte(value v) { return Val_long(leanox_objects(v)); }
