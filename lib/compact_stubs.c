/* Giving back a mapped .olean part before the GC would. The bigarray is
   left empty, so every later read through Compact's checked readers
   fails with Invalid_argument instead of touching unmapped memory, and
   its finalizer, seeing zero bytes, unmaps nothing. */
#define CAML_INTERNALS
#include <sys/mman.h>
#include <unistd.h>
#include <stdlib.h>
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
   mapping on MADV_DONTNEED. macOS keeps them resident whatever the
   advice, but they are clean file pages: its memory footprint does not
   count them and it reclaims them under pressure. Mapping the file again
   over them, the only way to drop them there, opened every part a second
   time, and an open costs about 80 us on macOS: on all of Mathlib that
   was 7-11 s of system time for no change in peak footprint (FASTER,
   2026-12-20). So macOS leaves them. False when no pages were given
   back. */
value leanox_drop(value v)
{
  struct caml_ba_array *b = Caml_ba_array_val(v);
  if ((b->flags & CAML_BA_MANAGED_MASK) != CAML_BA_MAPPED_FILE || b->proxy != NULL
      || b->num_dims != 1 || b->dim[0] == 0) return Val_false;
  uintnat page = sysconf(_SC_PAGESIZE);
  if ((uintnat) b->data % page != 0) return Val_false;
#ifdef __APPLE__
  return Val_false;
#else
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

/* Free an array that Ints.make allocated, now rather than when the
   collector finalizes it: its bytes are outside the heap, so they do not
   hasten a collection. The array is left empty with no data, so the
   finalizer frees nothing; the caller holds the only reference. */
value leanox_free(value v)
{
  struct caml_ba_array *b = Caml_ba_array_val(v);
  if ((b->flags & CAML_BA_MANAGED_MASK) == CAML_BA_MANAGED && b->proxy == NULL) {
    void *data = b->data;
    b->data = NULL;
    b->dim[0] = 0;
    free(data);
  }
  return Val_unit;
}

/* For the store cache (Store_cache). Positional reads and writes of a
   bigarray's bytes, so that domains share one descriptor; they release
   the runtime lock while the system works. */
#include <errno.h>
#include <string.h>
#include <stdlib.h>
#include <stdint.h>
#include <caml/memory.h>
#include <caml/signals.h>
#include <caml/unixsupport.h>

static void positional(value fd, value v, value off, value len, value at, int write)
{
  struct caml_ba_array *b = Caml_ba_array_val(v);
  intnat o = Long_val(off), n = Long_val(len), pos = Long_val(at);
  if (o < 0 || n < 0 || pos < 0 || (uintnat) (o + n) > caml_ba_byte_size(b))
    caml_invalid_argument("leanox positional i/o");
  char *p = (char *) b->data + o;
  int f = Int_val(fd);
  caml_enter_blocking_section();
  while (n > 0) {
    ssize_t r = write ? pwrite(f, p, n, pos) : pread(f, p, n, pos);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) { int e = r < 0 ? errno : EIO; caml_leave_blocking_section(); caml_unix_error(e, write ? "pwrite" : "pread", Nothing); }
    p += r; n -= r; pos += r;
  }
  caml_leave_blocking_section();
}

/* The bigarray is a root while the lock is released: without it, the
   collector of another domain could free the bytes being read. */
value leanox_pread(value fd, value v, value off, value len, value at)
{ CAMLparam5(fd, v, off, len, at); positional(fd, v, off, len, at, 0); CAMLreturn(Val_unit); }

value leanox_pwrite(value fd, value v, value off, value len, value at)
{ CAMLparam5(fd, v, off, len, at); positional(fd, v, off, len, at, 1); CAMLreturn(Val_unit); }

/* A 63-bit hash of the bytes [at, at + len) of a file, read with pread
   so that the bytes take no resident memory of the process. Four lanes
   of the xxHash64 round over 8-byte words; it detects corruption, it is
   not a cryptographic digest. */
#define P1 11400714785074694791ULL
#define P2 14029467366897019727ULL
static inline uint64_t rotl(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
static inline uint64_t round_(uint64_t h, uint64_t w) { return rotl(h + w * P2, 31) * P1; }

value leanox_hash_file(value fd, value at, value len)
{
  intnat pos = Long_val(at), n = Long_val(len);
  int f = Int_val(fd);
  size_t cap = 1 << 20;
  unsigned char *buf = malloc(cap);
  if (buf == NULL) caml_raise_out_of_memory();
  uint64_t h[4] = { 1, 2, 3, 4 };
  uint64_t total = (uint64_t) n;
  int err = 0;
  caml_enter_blocking_section();
  while (n > 0) {
    size_t want = (size_t) n < cap ? (size_t) n : cap;
    ssize_t r = pread(f, buf, want, pos);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) { err = r < 0 ? errno : EIO; break; }
    size_t i = 0;
    for (; i + 32 <= (size_t) r; i += 32) {
      uint64_t w[4];
      memcpy(w, buf + i, 32);
      h[0] = round_(h[0], w[0]); h[1] = round_(h[1], w[1]);
      h[2] = round_(h[2], w[2]); h[3] = round_(h[3], w[3]);
    }
    for (; i < (size_t) r; i++) h[0] = round_(h[0], buf[i]);
    pos += r; n -= r;
  }
  caml_leave_blocking_section();
  free(buf);
  if (err) caml_unix_error(err, "pread", Nothing);
  uint64_t x = rotl(h[0], 1) + rotl(h[1], 7) + rotl(h[2], 12) + rotl(h[3], 18) + total;
  x ^= x >> 33; x *= P2; x ^= x >> 29; x *= P1; x ^= x >> 32;
  return Val_long((intnat) (x >> 2));
}

/* Map [len] bytes of a file at [at] over the start of a reservation
   (Ints.reserve), private and writable: the pages are the file's until
   a domain writes one, which then becomes its own. [at] and the
   reservation are page-aligned and the file holds the whole last page.
   False when the mapping could not be made. */
value leanox_map_into(value v, value fd, value at, value len)
{
  struct caml_ba_array *b = Caml_ba_array_val(v);
  uintnat page = sysconf(_SC_PAGESIZE);
  uintnat n = Long_val(len), pos = Long_val(at);
  if ((b->flags & CAML_BA_MANAGED_MASK) != CAML_BA_EXTERNAL || b->num_dims != 1
      || (uintnat) b->data % page != 0 || pos % page != 0) return Val_false;
  n = (n + page - 1) / page * page;
  if (n == 0) return Val_true;
  if (n > caml_ba_byte_size(b)) return Val_false;
  void *p = mmap(b->data, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, Int_val(fd), (off_t) pos);
  return Val_bool(p == b->data);
}
