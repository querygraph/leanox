/* Gather parameters from the caller while the new frame is private.
   No allocation or callback may intervene before the last store. */
#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>

CAMLprim value leanox_gather(value size, value offset, value caller, value args)
{
  CAMLparam2(caller, args);
  mlsize_t n = Long_val(size), start = Long_val(offset), count = Wosize_val(args);
  if (n > Max_wosize || start > n || count > n - start)
    caml_invalid_argument("IR frame layout");
  /* caml_alloc fills scanned slots with Val_unit, also Ir_value.unit.
     Small nonempty frames are young. Larger frames can point from
     the major heap into the nursery, so register each such store. */
  value frame = caml_alloc(n, 0);
  for (mlsize_t i = 0; i < count; i++) {
    /* Ir.arg is Irrelevant (immediate) or Var of a resolved slot. */
    value arg = Field(args, i);
    if (Is_long(arg)) continue;
    mlsize_t slot = Long_val(Field(arg, 0));
    if (slot >= Wosize_val(caller)) caml_invalid_argument("IR frame source");
    value v = Field(caller, slot);
    if (n <= Max_young_wosize) Field(frame, start+i) = v;
    else caml_initialize(&Field(frame, start+i), v);
  }
  CAMLreturn(frame);
}
