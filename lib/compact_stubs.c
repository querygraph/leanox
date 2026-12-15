/* Giving back a mapped .olean part before the GC would. The bigarray is
   left empty, so every later read through Compact's checked readers
   fails with Invalid_argument instead of touching unmapped memory, and
   its finalizer, seeing zero bytes, unmaps nothing. */
#define CAML_INTERNALS
#include <sys/mman.h>
#include <unistd.h>
#include <caml/mlvalues.h>
#include <caml/bigarray.h>

value leanox_unmap(value v)
{
  struct caml_ba_array *b = Caml_ba_array_val(v);
  if ((b->flags & CAML_BA_MANAGED_MASK) == CAML_BA_MAPPED_FILE && b->proxy == NULL
      && b->num_dims == 1 && b->dim[0] > 0) {
    uintnat page = sysconf(_SC_PAGESIZE);
    uintnat delta = (uintnat) b->data % page;
    void *addr = (char *) b->data - delta;
    uintnat len = b->dim[0] + delta;
    b->dim[0] = 0;
    munmap(addr, len);
  }
  return Val_unit;
}
