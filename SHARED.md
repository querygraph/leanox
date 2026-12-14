# Shared closed values: design

Status (2026-12-14): shelved. The measured bound below is about 7% of the
eight-domain kernel, and stage 1 (fixed arenas) was reverted as a failure
mode without a gain. The redesign was prototyped in a second evaluator,
since merged back into `lib/nbe.ml`.

## Why

The store is frozen: every domain reads the same term nodes without locks.
A value with no free variables depends only on frozen store terms and a
universe instantiation, so what one domain learns about it holds for every
domain and every session. That is a monotone fact: it only goes from
unknown to known, and two domains racing to record it record the same
thing.

Today each domain keeps private values and forgets them at each session.
On Lean, eight domains do 1.36 times the work of one. Of what they repeat,
about three quarters of the values and 86% of the unfoldings are closed
(`HANDOFF.md`, 2026-12-14). slean has the same per-worker structure and the
same waste.

## What is shared

- **Closed values**, in one append-only arena readable by every domain.
- **What they refer to**: spine runs, universe substitutions, level lists,
  levels, and the environments of closed closures. A shared value refers
  only to shared things.
- **Facts about closed values**: the unfolding and the weak head normal
  form, each published once into the value's own slot.

Private to a domain, as now: open values, environments with free variables,
local variables, the lossy caches, the stack.

## How

- **One id space, two regions.** Shared ids live above a fixed boundary,
  so the region is one comparison. Each region is an array that never moves
  once a domain has seen it: shared arrays are reserved at full size up
  front (virtual memory, touched only as used), so readers never reload a
  field that could change under them.
- **Publishing a value.** A domain builds a candidate closed value in its
  private scratch space, then interns it into the shared table. It claims an
  arena slot with an atomic increment, writes the value, and publishes its
  id into the hash table with a compare-and-swap. Losing a race means
  another domain published the same value; the loser takes the winner's id.
  Readers see a slot only after its contents are written (release on
  publish, acquire on read).
- **Publishing a fact.** The unfolding and normal-form slots start empty and
  are set with a compare-and-swap. A domain that finds one set uses it.
- **Sessions** clear only the private region.
- **Bounds.** The shared arena grows for the whole run. On Lean, one domain
  makes 6.9M closed values in total, so a few hundred megabytes of reserved
  arena suffice. Overflowing the reservation falls back to private
  allocation.

## Stages, each measured against `Nbe`

1. Reserve-and-never-move arrays for the private region (no sharing yet):
   no field reloads in the hot path. Must not be slower.
2. Shared levels, level lists and substitutions (small, interned, closed).
3. Shared closed values and spines, interned with compare-and-swap; closed
   closures' environments shared.
4. Published unfoldings and normal forms.

## Measured bound (2026-12-14, before stage 2)

Lean, Nbe2, whole run: one domain 99.4G instructions and 39.7G cycles;
eight domains 108.5G instructions and 50.6G cycles. Eight domains repeat
only 9% of the instructions (9G); the larger cost is 16% more cycles per
instruction, from domains contending for caches and memory, which sharing
does not remove and may worsen through coherence traffic on shared tables.
Removing every repeated closed instruction would save at most about 7% of
the eight-domain kernel (about 0.15s of 2.2s on Lean), before the cost of
telling shared ids from private ones in every value access.

## Expected gain (estimated before the bound above)

At eight domains, most of the repeated closed work: about 0.3–0.4s of
Lean's 1.6s kernel. On one domain, little: larger sessions, which keep
values longer, were measured as noise.
