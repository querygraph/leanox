"""Check that independent hosts can cover the stock suite exactly once."""
from collections import Counter
from pathlib import Path
from subprocess import check_output, run
import sys

checker, headers = sys.argv[1:]
command = [sys.executable, Path(__file__).with_name("stock.py"), checker, "--full",
           "--plan", "--headers", headers]


def plan(size, shard, jobs):
    result = run([*command, "--batch-size", str(size), "--shard", shard, "--jobs", str(jobs)],
                 capture_output=True, text=True)
    if result.returncode:
        sys.exit(result.stderr)
    groups = [line.split("\t") for line in result.stdout.splitlines()]
    return groups, result.stderr.split()[-1]


single, _ = plan(1, "1/1", 1)
whole, digest = plan(8, "1/1", 2)
left, a = plan(8, "1/2", 1)
right, b = plan(8, "2/2", 4)
assert a == b == digest
assert left == whole[::2] and right == whole[1::2]
expected = Counter(name for group in single for name in group)
assert len(expected) == len(single) and set(expected.values()) == {1}
assert Counter(name for group in left + right for name in group) == expected

# Walk the import graph independently of the greedy grouping algorithm.
root = check_output(["lean", "--print-prefix"], text=True).strip()
graph = {}
for line in check_output([headers, "2", root, "--imports"], text=True).splitlines():
    name, *parents = line.split("\t")
    graph[name] = parents
for group in whole:
    assert 1 <= len(group) <= 8
    reached = set()
    todo = [parent for name in group for parent in graph[name]]
    while todo:
        node = todo.pop()
        assert node not in group, (group, node)
        if node not in reached:
            reached.add(node)
            todo.extend(graph[node])

for bad in ("0/2", "3/2", "1/0", "1/99999", "two"):
    result = run([*command, "--shard", bad], capture_output=True, text=True)
    assert result.returncode and "shard" in result.stderr, bad
print(f"Two shards cover {len(expected)} modules in {len(whole)} independent builds")
