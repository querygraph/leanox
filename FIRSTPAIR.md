# The LeanOx Guide on First Pair

slug: leanox
shelf: programming, querygraph
default_edition: full

## Ownership

LeanOx owns [the guide](guide/), [the cover and headboard](cover/), [the manifest](book.build.json) and [the typesetting](guide/book/). First Pair owns the builder, the catalog, the readers and the uploads. Read `~/src/firstpair/AGENTS.md` before you publish. The cover should match `~/icloud/art/leanox-cover-trio-firstpair.png` byte for byte.

## Build

```sh
python3 guide/check.py PACKAGE        # an unpacked release: what the guide prints is what LeanOx prints
"$HOME/src/firstpair/publishing/scripts/build-library-book.sh" --repo-root "$PWD"
```

The version in `book.build.json` is that of the LeanOx release that the guide runs. Generated files in `guide/book/build` and `guide/book/dist` stay out of Git.

## Publish

Commit and push LeanOx, build from that commit, and then run this in `~/src/firstpair`:

```sh
publish_leanox_guide() {
  npm run library:publish -- "$HOME/src/leanox" \
    --title "The LeanOx Guide" \
    --kicker "A second checker for Lean proofs" \
    --accent "#b8391a" \
    --description "Check a compiled Lean proof again, with a second kernel. Catch a false theorem that builds without a warning, find out what a proof takes on trust, edit a proof by hand, and see how a wrong addition proves that 0 is 1. Every command is shown with what it printed." \
    --source "https://github.com/querygraph/leanox" \
    --tags "LeanOx,Lean,OxCaml,Proof checker,Formal verification,Mathlib" \
    --lang en "$@"
}
publish_leanox_guide --dry-run --no-build --no-smoke --no-deploy --no-icloud
publish_leanox_guide --no-deploy
```

Pushing First Pair deploys it. Compare the public [PDF](https://firstpair.org/leanox/pdf/) and [EPUB](https://firstpair.org/leanox/epub/) with the build, and open [the reader](https://firstpair.org/read/leanox/).

## Published editions

- **0.3.3-c1dcc9a6**, 2026-12-25: with the results of the Lean Kernel Arena. First Pair published it in [e238dd6](https://github.com/firstpair/firstpair/commit/e238dd6). The public PDF and EPUB matched the build.
- **0.3.3-71dc5a5c**, 2026-12-24: with LeanOx 0.3.3. First Pair published it in [1dda1f6](https://github.com/firstpair/firstpair/commit/1dda1f6). The public PDF and EPUB matched the build.
- **0.3.2-ece9777f**, 2026-12-24: the first edition, with LeanOx 0.3.2. First Pair published it in [75504e6](https://github.com/firstpair/firstpair/commit/75504e6). The public PDF and EPUB matched the build.
