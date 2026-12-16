# Shared verified modules

Start with the [design and conformance guide](DESIGN.md).
The shared tree keeps host compilers outside the contract. Both backends
consume the same [requests](requests), Lean sources, negative
fixtures and [observations](../examples/verified_access/parity.jsonl).
The examples and design originate in [LeanOx](https://github.com/querygraph/leanox/tree/verified-modules).

Run from the shared root with Python 3.10+ and the pinned Lean toolchain.

```sh
python3 -B vermod/request.py
python3 -B -m unittest discover -s vermod
(cd examples/verified_access && python3 -B check_vectors.py)
lean proofs/Scheduler.lean
```

For live integration, point the host adapter at this directory. For an
offline snapshot run the following from the consuming project or a fresh
subdirectory. Review the revision and its paths first.

```sh
python3 -B /path/to/vermod/shared/vermod/sync.py /path/to/vermod REVISION
python3 -B vermod/sync.py
```

Commit the imported files and vermod.lock together. The updater refuses
modified inputs, collisions and implicit deletions. Change shared contracts
upstream and repin both consumers. Record the same commit on both sides.
An offline check detects drift against a reviewed lock. It does not
authenticate the publisher or verify the generated libraries.
