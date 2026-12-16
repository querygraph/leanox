/* Fill parameters while the new frame is private. No allocation or
   callback may intervene between the first and last stores. */
#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>

/* Small frames are young. Register major-to-minor pointers when
   initializing a large frame. */
static inline void put(value frame, mlsize_t n, mlsize_t i, value v)
{
  if (n <= Max_young_wosize) Field(frame, i) = v;
  else caml_initialize(&Field(frame, i), v);
}

static inline value fresh(mlsize_t n, mlsize_t start, value args)
{
  if (n > Max_wosize || start > n || Wosize_val(args) > n - start)
    caml_invalid_argument("IR frame layout");
  if (n == 0 || n > Max_young_wosize) return caml_alloc(n, 0);
  /* Only the locals need initialization. The prefix and operands
     are written exactly once before the frame becomes visible. */
  mlsize_t params = start + Wosize_val(args);
  value frame = caml_alloc_small(n, 0);
  for (mlsize_t i = params; i < n; i++) Field(frame, i) = Val_unit;
  return frame;
}

static inline void copy_args(value frame, mlsize_t n, mlsize_t start,
                             value caller, value args)
{
  mlsize_t count = Wosize_val(args);
  for (mlsize_t i = 0; i < count; i++) {
    /* Ir.arg is Irrelevant (immediate) or Var of a resolved slot. */
    value arg = Field(args, i);
    value v = Val_unit;
    if (Is_block(arg)) {
      mlsize_t slot = Long_val(Field(arg, 0));
      if (slot >= Wosize_val(caller)) {
        /* Raising can collect. Finish the young block first. */
        if (n <= Max_young_wosize)
          for (; i < count; i++) Field(frame, start+i) = Val_unit;
        caml_invalid_argument("IR frame source");
      }
      v = Field(caller, slot);
    }
    put(frame, n, start+i, v);
  }
}

CAMLprim value leanox_gather(value size, value caller, value args)
{
  CAMLparam2(caller, args);
  mlsize_t n = Long_val(size);
  value frame = fresh(n, 0, args);
  copy_args(frame, n, 0, caller, args);
  CAMLreturn(frame);
}

CAMLprim value leanox_gather_bound(value size, value caller, value args, value bound)
{
  CAMLparam3(bound, caller, args);
  mlsize_t n = Long_val(size), start = Wosize_val(bound);
  value frame = fresh(n, start, args);
  for (mlsize_t i = 0; i < start; i++)
    put(frame, n, i, Field(bound, i));
  copy_args(frame, n, start, caller, args);
  CAMLreturn(frame);
}
