/* Frozen images (FROZEN-IMAGES.md): a compacted region translated once
   into OxCaml values outside the collected heap.

   Every block written here has the NOT_MARKABLE colour: the collector
   never marks, scans, moves or frees it. The invariant that makes this
   sound: an image block points only to image blocks, immediates and
   static data (the extension-constructor slots of Ir_value's image host
   kinds). Nothing writes to an image after it is made; a constructor's
   identity word is set here, so claiming it never writes.

   Constructors take the layout of Lean_obj: block tag = Lean index + 1,
   the object fields, the scalar area as raw words, the identity word,
   with reserved bits = object count + 1 (a mixed block). A string is an
   OxCaml string. An array is an Image_array host block over a payload
   block [identity; elements]; a big natural is an Image_nat host block
   over a string [sign byte; magnitude, little-endian]. A region whose
   objects fall outside these (a constructor of more than 254 fields, a
   scalar array, a thunk, a boxed scalar wider than an OxCaml int) is
   not translated, and the caller keeps reading it in place. */
#define CAML_INTERNALS
#include <caml/mlvalues.h>
#include <caml/gc.h>
#include <caml/shared_heap.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/fail.h>
#include <caml/bigarray.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

/* A translated region: where its objects lay (Lean offsets, ascending)
   and the value each became. Kept for the process: later regions point
   into it. */
typedef struct {
  intptr_t base; long first, limit;
  long count; uint32_t *offs; value *vals;
  long ndeps; long *deps;     /* image indexes, searched in order */
} image;

static image *images; static long nimages, capimages;

static inline uint64_t rd64(const unsigned char *d, long o) { uint64_t x; memcpy(&x, d + o, 8); return x; }
static inline uint32_t rd32(const unsigned char *d, long o) { uint32_t x; memcpy(&x, d + o, 4); return x; }
static inline uint16_t rd16(const unsigned char *d, long o) { uint16_t x; memcpy(&x, d + o, 2); return x; }

/* The size of the object at [o] in Lean's layout, 8-aligned; 0 if its
   kind is not translated. */
static long lean_size(const unsigned char *d, long o, long limit) {
  int tag = d[o + 7], other = d[o + 6]; long size;
  if (tag <= 244 || tag == 250) size = rd16(d, o + 4);
  else if (tag == 246) size = 24 + 8 * (long)rd64(d, o + 16);
  else if (tag == 249) size = 32 + (long)rd64(d, o + 16);
  else return 0;
  (void)other;
  size = (size + 7) & ~7L;
  if (size < 16 || size > limit - o) return 0;
  return size;
}

/* Image words for the object at [o] (header included). */
static long image_words(const unsigned char *d, long o, int gmp, long size) {
  int tag = d[o + 7];
  if (tag <= 244) {
    long n = d[o + 6], scalar = size - 8 - 8 * n;
    return 1 + n + (scalar + 7) / 8 + 1;
  }
  if (tag == 246) { long n = rd64(d, o + 8); return (1 + 1 + 1) + (1 + 1 + n); }
  if (tag == 249) { long len = rd64(d, o + 8) - 1; return 1 + len / 8 + 1; }
  /* 250: host block + string of 1 + magnitude bytes */
  long mag = gmp ? 8 * labs((long)(int32_t)rd32(d, o + 12)) : 4 * (long)rd64(d, o + 16);
  return 3 + 1 + (1 + mag) / 8 + 1;
}

static long find(image *im, intptr_t ptr) {
  long at = ptr - im->base;
  if (at < im->first || at >= im->limit) return -1;
  long lo = 0, hi = im->count - 1;
  while (lo <= hi) {
    long mid = (lo + hi) / 2;
    if ((long)im->offs[mid] == at) return mid;
    if ((long)im->offs[mid] < at) lo = mid + 1; else hi = mid - 1;
  }
  return -2;
}

/* While a region is translated, its objects by offset / 8 (index + 1,
   0 between objects), so a pointer into it is one read. Freed after. */
static uint32_t *dense;

/* The value a Lean pointer word becomes; 0 (not a valid value here)
   when it cannot be translated. */
static value resolve(image *self, image **deps, long ndeps, uint64_t w) {
  if (w & 1) {
    uint64_t n = w >> 1;
    if (n > (uint64_t)Max_long) return 0;
    return Val_long((long)n);
  }
  long i;
  long at = (intptr_t)w - self->base;
  if (dense && at >= self->first && at < self->limit) {
    if (at & 7) return 0;
    uint32_t k = dense[at >> 3];
    return k ? self->vals[k - 1] : 0;
  }
  i = find(self, (intptr_t)w);
  if (i >= 0) return self->vals[i];
  if (i == -2) return 0;
  for (long k = 0; k < ndeps; k++) {
    i = find(deps[k], (intptr_t)w);
    if (i >= 0) return deps[k]->vals[i];
    if (i == -2) return 0;
  }
  return 0;
}

/* translate data first limit base identity_base deps gmp array_proto nat_proto:
   the image index, or -1 if the region is not translated. */
value leanox_image_translate(value args) {
  value vdata = Field(args, 0), vfirst = Field(args, 1), vlimit = Field(args, 2),
        vbase = Field(args, 3), videntity = Field(args, 4), vdeps = Field(args, 5),
        vgmp = Field(args, 6), array_proto = Field(args, 7), nat_proto = Field(args, 8);
  const unsigned char *d = Caml_ba_data_val(vdata);
  long first = Long_val(vfirst), limit = Long_val(vlimit);
  intptr_t base = Long_val(vbase); long identity = Long_val(videntity);
  int gmp = Bool_val(vgmp);
  long ndeps = Wosize_val(vdeps);
  image *deps[ndeps > 0 ? ndeps : 1];
  /* Pass 1: object offsets and image size. */
  long count = 0, words = 0;
  for (long o = first; o < limit; ) {
    long s = lean_size(d, o, limit);
    if (s == 0) return Val_long(-1);
    if (d[o + 7] <= 244 && d[o + 6] > 254) return Val_long(-1);
    words += image_words(d, o, gmp, s); count++; o += s;
  }
  uint32_t *offs = malloc(count * sizeof *offs);
  value *vals = malloc(count * sizeof *vals);
  value *mem = calloc(words ? words : 1, sizeof(value));
  if (!offs || !vals || !mem) caml_raise_out_of_memory();
  /* Pass 2a: where each object goes (pointers may point forward). */
  long i = 0, at = 0;
  for (long o = first; o < limit; i++) {
    long s = lean_size(d, o, limit);
    offs[i] = (uint32_t)o;
    int tag = d[o + 7];
    long n = d[o + 6], scalar = s - 8 - 8 * n;
    if (tag <= 244 && n == 0 && scalar == 0) vals[i] = Val_long(tag);
    else if (tag == 246 || tag == 250) vals[i] = (value)(mem + at + 1);   /* the host block */
    else vals[i] = (value)(mem + at + 1);
    at += image_words(d, o, gmp, s); o += s;
  }
  if (nimages == capimages) {
    capimages = capimages ? 2 * capimages : 64;
    images = realloc(images, capimages * sizeof *images);
  }
  long *depk = malloc((ndeps > 0 ? ndeps : 1) * sizeof *depk);
  for (long k = 0; k < ndeps; k++) depk[k] = Long_val(Field(vdeps, k));
  image *self = &images[nimages];
  *self = (image){ base, first, limit, count, offs, vals, ndeps, depk };
  for (long k = 0; k < ndeps; k++) deps[k] = &images[depk[k]];
  dense = calloc((limit >> 3) + 1, sizeof *dense);
  if (!dense) caml_raise_out_of_memory();
  for (long j = 0; j < count; j++) dense[offs[j] >> 3] = (uint32_t)(j + 1);
  /* Pass 2b: emit. */
  i = 0; at = 0;
  for (long o = first; o < limit; i++) {
    long s = lean_size(d, o, limit), w = image_words(d, o, gmp, s);
    value *h = mem + at; int tag = d[o + 7];
    if (tag <= 244) {
      long n = d[o + 6], scalar = s - 8 - 8 * n, sw = (scalar + 7) / 8;
      if (!(n == 0 && scalar == 0)) {
        h[0] = Make_header_with_reserved(n + sw + 1, tag + 1, NOT_MARKABLE, n + 1);
        for (long f = 0; f < n; f++) {
          value v = resolve(self, deps, ndeps, rd64(d, o + 8 + 8 * f));
          if (v == 0) goto refuse;
          h[1 + f] = v;
        }
        memcpy(h + 1 + n, d + o + 8 + 8 * n, scalar);
        h[1 + n + sw] = (value)(identity + o);
      }
    } else if (tag == 249) {
      long len = rd64(d, o + 8) - 1, ws = len / 8 + 1;
      h[0] = Make_header(ws, String_tag, NOT_MARKABLE);
      memcpy(h + 1, d + o + 32, len);
      ((unsigned char *)(h + 1))[ws * 8 - 1] = (unsigned char)(ws * 8 - 1 - len);
    } else if (tag == 246) {
      long n = rd64(d, o + 8);
      value *p = h + 3;
      h[0] = Make_header(2, 0, NOT_MARKABLE);
      h[1] = Field(array_proto, 0);
      h[2] = (value)(p + 1);
      p[0] = Make_header(1 + n, 0, NOT_MARKABLE);
      p[1] = Val_long(identity + o);
      for (long e = 0; e < n; e++) {
        value v = resolve(self, deps, ndeps, rd64(d, o + 24 + 8 * e));
        if (v == 0) goto refuse;
        p[2 + e] = v;
      }
    } else { /* 250 */
      long mag; int neg; long off;
      if (gmp) { int32_t sz = (int32_t)rd32(d, o + 12); mag = 8 * labs((long)sz); neg = sz < 0; off = 24; }
      else { mag = 4 * (long)rd64(d, o + 16); neg = d[o + 8] == 1; off = 32; }
      value *p = h + 3; long ws = (1 + mag) / 8 + 1;
      h[0] = Make_header(2, 0, NOT_MARKABLE);
      h[1] = Field(nat_proto, 0);
      h[2] = (value)(p + 1);
      p[0] = Make_header(ws, String_tag, NOT_MARKABLE);
      unsigned char *b = (unsigned char *)(p + 1);
      b[0] = neg; memcpy(b + 1, d + o + off, mag);
      b[ws * 8 - 1] = (unsigned char)(ws * 8 - 1 - (1 + mag));
    }
    at += w; o += s;
  }
  free(dense); dense = NULL;
  return Val_long(nimages++);
refuse:
  free(dense); dense = NULL;
  free(offs); free(vals); free(mem); free(depk);
  return Val_long(-1);
}

/* The value at Lean address [ptr], in image [k] or its dependencies. */
value leanox_image_value(value vk, value vptr) {
  image *im = &images[Long_val(vk)];
  image *deps[im->ndeps > 0 ? im->ndeps : 1];
  for (long k = 0; k < im->ndeps; k++) deps[k] = &images[im->deps[k]];
  value v = resolve(im, deps, im->ndeps, (uint64_t)Long_val(vptr));
  if (v == 0) caml_failwith("image: no object at the root address");
  return v;
}
