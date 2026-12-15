/* Giving back a mapped .olean part before the GC would. The bigarray is
   left empty, so every later read through Compact's checked readers
   fails with Invalid_argument instead of touching unmapped memory, and
   its finalizer, seeing zero bytes, unmaps nothing. */
#define CAML_INTERNALS
#include <sys/mman.h>
#include <unistd.h>
#include <fcntl.h>
#include <caml/mlvalues.h>
#include <caml/bigarray.h>
#include <caml/fail.h>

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

/* Giving back the resident pages of a mapped part that stays mapped:
   they are read again from the file when next touched. Every page of a
   part is read-only and as in the file, so a domain reading it meanwhile
   only faults the page back in. Linux drops the pages of a private file
   mapping on MADV_DONTNEED; macOS keeps them resident (MADV_DONTNEED and
   MADV_FREE leave the resident size as it is), so there the file is
   mapped again over the same addresses, which replaces the mapping and
   its pages at once. False when the pages could not be given back. */
value leanox_drop(value v, value path)
{
  struct caml_ba_array *b = Caml_ba_array_val(v);
  if ((b->flags & CAML_BA_MANAGED_MASK) != CAML_BA_MAPPED_FILE || b->proxy != NULL
      || b->num_dims != 1 || b->dim[0] == 0) return Val_false;
  uintnat page = sysconf(_SC_PAGESIZE);
  if ((uintnat) b->data % page != 0) return Val_false;
#ifdef __APPLE__
  int fd = open(String_val(path), O_RDONLY | O_CLOEXEC);
  if (fd < 0) return Val_false;
  void *p = mmap(b->data, b->dim[0], PROT_READ, MAP_PRIVATE | MAP_FIXED, fd, 0);
  close(fd);
  return Val_bool(p == b->data);
#else
  (void) path;
  return Val_bool(madvise(b->data, b->dim[0], MADV_DONTNEED) == 0);
#endif
}

/* An array of n 32-bit integers in reserved address space: pages are
   zero and take memory only once written. MAP_NORESERVE keeps a
   reservation larger than memory from being refused. External to the
   runtime: Ints.reserve unmaps it with leanox_unreserve once the
   collector finds it unreachable. */
value leanox_reserve(value n)
{
  intnat count = Long_val(n);
  size_t bytes = (size_t) count * 4;
#ifndef MAP_NORESERVE
#define MAP_NORESERVE 0
#endif
  void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) caml_failwith("cannot reserve address space for terms");
  return caml_ba_alloc_dims(CAML_BA_INT32 | CAML_BA_C_LAYOUT | CAML_BA_EXTERNAL, 1, p, count);
}

value leanox_unreserve(value v)
{
  struct caml_ba_array *b = Caml_ba_array_val(v);
  if ((b->flags & CAML_BA_MANAGED_MASK) == CAML_BA_EXTERNAL && b->proxy == NULL
      && b->num_dims == 1 && b->dim[0] > 0) {
    size_t bytes = (size_t) b->dim[0] * 4;
    b->dim[0] = 0;
    munmap(b->data, bytes);
  }
  return Val_unit;
}
