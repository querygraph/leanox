# Frozen images: imported objects as ordinary values

Status: built (c98d367) and on by default since the user's decision on
2026-12-20; `LEANOX_IMAGES=0` reads regions in place. Measurements in
FASTER.md (2026-12-20, frozen images).

## Why

An imported `.olean` object is read today through a view: each pointer
read out of a compacted region allocates a `Packed {region; at}` host
block, finds the region holding the address (`Region.locate`, a search
over dependencies), and every field, tag or scalar read decodes Lean's
header from the region's bytes. On a library build (30 Lean.Meta
modules in one runner, FASTER 2026-12-20) these reads are about 11% of
self time, and views are part of the 5-6% the minor collector spends
promoting. Per-read validation is under 1% of cycles (measured), so the
cost is the views and the indirection, not the checks.

Target: an imported object is an OxCaml value laid out exactly as a
constructor made at run time, outside the collected heap. A field read
is one load; no view, no region search, no promotion. Bound: the 11%
of reads plus the views' share of promotion, so at most about 10-15% of
a module's time, consistent with the value-representation bound in
FASTER. It does not close the 4-5x gap to stock by itself.

## Design

- **Translate a region once.** When a region is first needed, write an
  image of it in OxCaml layout into memory the collector never moves or
  frees: constructors as `Lean_obj` constructors (tag = Lean index + 1,
  object fields, scalar words, identity word), strings as OxCaml
  strings, big naturals as Zarith blocks, arrays as an immutable image
  array host kind (see below; not `Varray`). Pointers are relocated to image
  addresses; Lean's boxed scalars (`n<<1|1`) already are OxCaml ints.
- **Out-of-heap headers.** Every image block gets the `NOT_MARKABLE`
  colour, which OCaml 5 (and this OxCaml, `shared_heap.h`) treats as
  out-of-heap: never marked, scanned, moved or freed. The image is
  frozen once published, and every domain reads it without locks, the
  frozen store of GOAL.md.
- **Invariant:** an image block points only to image blocks, immediates
  and static data (extension-constructor slots, Zarith's custom
  operations). It never points to a collectable heap block, because the
  collector never scans it. The translator is the only writer, and it
  writes nothing that refers to the heap.
- **Identity.** A constructor's identity word is claimed by
  compare-and-set today; an image constructor's is its address, written
  at translation, so `ptrAddr` stays stable and unique.
- **Never mutated.** Lean's in-place updates must treat an image value
  as shared: an image array's first update copies it into a heap
  `Varray`, as it already does for views. Writing into an image
  block would also be unsound for the collector (no write barrier
  applies), so this is a hard invariant, checked in debug builds.
- **Lifetime.** Images live as long as the process. A long-lived runner
  (`--compile-many`) keeps its regions across modules already
  (Ir_region.regions), so the translation is paid once per runner.

## Costs and risks

- **Translation time.** `import Lean` maps about 376 MB of .olean data.
  Copying and relocating it is a memory-bandwidth pass, roughly 0.2-0.5
  s per process, parallel across regions. That is fine once per
  long-lived runner and too much for a one-module compile of a second.
  A disk cache of images keyed by the .olean's hash, mapped at a fixed
  address with a small patch list for process-specific pointers
  (extension-constructor slots, Zarith operations), would remove most
  of it; this is a second step, measured separately.
- **Memory.** An image is about the size of its region (Lean's 8-byte
  header becomes OxCaml's header plus the identity word: +8 bytes a
  constructor), not shared between processes unless the disk cache is
  mapped privately.
- **Layout coupling.** The translator must produce exactly the blocks
  `Lean_obj`, `Varray` and Zarith expect. One module owns that
  knowledge; the shapes it emits are tested against blocks the runtime
  builds (`Ctor_shapes`, the existing view-versus-heap tests in
  `test/ir_expr_equal_test.ml`).
- **What goes away.** `Packed`, `Region.locate`, `block_leaf`,
  `unpack`/`view` on the read path and the in-place comparison
  (`Not_in_place`) code: one representation for every Lean value.

## Census (step 1, done)

The .olean files under Init, Std and Lean of 4.37.0 (2,484 files,
373.4 MB; a standalone walk by object size, 0 errors): 9,256,921
constructors (315.6 MB), 488,698 strings (22.4 MB), 480,686 arrays
(35.1 MB), 26 big naturals; no closures, thunks or other kinds. An
image adds 8 bytes a constructor (the identity word, +74 MB) and a host
block and Varray record an array (about +24 MB): about 470 MB.

This prices the main cost. Mapped .olean pages are shared by every
worker process through the page cache today; an image built in each
process is private. Eight workers would hold about 3.8 GB more than
now. Images stay affordable only if they are shared too: a disk cache
of images mapped read-only and shared. That needs no per-process
pointers in them, but an `Array` host block points to its
extension-constructor slot, whose address varies with each process
(ASLR). So arrays would need a representation without
process-specific pointers before images can be shared, and step 4
moves ahead of step 3.

## Feasibility spike (done, outside the repository)

A standalone OxCaml 5.4.0+ox program built one million out-of-heap
constructor blocks in C, shaped as `Lean_obj` constructors (tag 2, two
object fields, a raw scalar word and an identity word: a mixed block
with reserved bits 3, colour `NOT_MARKABLE`), chained through their
first field. Heap arrays and tuples pointing into the image were
allocated and dropped around them. Five rounds of `Gc.full_major` and
`Gc.compact` on one domain, then four domains allocating, reading the
whole chain and forcing major collections concurrently, then a
compaction: every sum correct, identities and tags intact. So the
runtime accepts such blocks as values; the open risks are the
translator's own invariants (no image-to-heap pointer, no writes), not
the collector.

A second spike built an out-of-heap extensible-variant block (tag 0,
the constructor slot copied from a live value, a payload) for a
top-level `type host += Img of int`: it matched as `Img 41` through
five rounds of full major collection and compaction with heavy
allocation around it. The slot of a top-level extension constructor is
static data, never moved, so image host blocks may point to it.

## Arrays cannot be frozen Varrays

A frozen `Varray` is written after it is made: its first update
replaces the cell's state with a heap buffer (`c.state <- Root (buf,0)`,
Varray.buffer), readers take its lock by compare-and-set, and its `id`
is claimed in place. In an image those writes would store heap pointers
where the collector never looks, the one unsound case. An image array
is therefore a host value of its own, immutable: an out-of-heap block
of elements read directly, whose first update copies into a fresh heap
`Varray` without writing to the image, as compacted arrays do today
(`packed_array`). Every array operation (Ir_value's array externs, the
generator's `Fast.array_*`, equality, hashing, Varray conversions)
gains that case in place of the `Packed` one, so the prototype changes
the array paths as well as the reads. Today compacted arrays reach
the runtime only through `unpack` (a fresh `Varray.frozen` over the
region on each view) and three fast paths (`array_size`, `array_get`,
`array_get_or` in Ir_value), so an image array mirrors exactly those:
a host block `Image_array` whose payload is an out-of-heap block of
elements, unpacked by `view` into a `Varray.frozen` reading it. Big
naturals (26 in these files) are a host block over their raw limbs,
decoded by `view` as today. The work is the translator (C, two passes:
sizes and relocation, then emission), those Ir_value cases, and
loading images instead of regions behind a flag; several days.

## Plan, each step measured before the next

1. Census of the regions by object kind and size (done, above).
2. A translator for constructors, strings and naturals only, arrays
   still as views, behind a flag: compare outputs with stock on Std,
   A/B InferType, Balancing and the 30-module Lean.Meta runner.
3. Arrays as frozen `Varray`s; remove views if 2-3 pay.
4. The disk cache, only if translation time shows in one-module
   compiles.
