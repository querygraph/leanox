"""Schedule source builds by the longest remaining chain of imports."""
from graphlib import TopologicalSorter
from heapq import heappop, heappush


def priorities(imports, sizes):
    # Each process pays startup plus work roughly proportional to source
    # bytes. Charge one average source file for startup, so short forwarding
    # modules on a long chain still count. Only relative costs matter.
    startup = sum(sizes.values()) // max(1, len(sizes))
    cost = dict.fromkeys(imports, 0)
    for module in reversed(list(TopologicalSorter(imports).static_order())):
        cost[module] += startup + sizes[module]
        for dep in imports[module]:
            cost[dep] = max(cost[dep], cost[module])
    return cost


class BuildQueue:
    """Only successful builds release their dependents. One coordinator
    owns both the dependency graph and the ready queue."""

    def __init__(self, imports, sizes):
        self.priority = priorities(imports, sizes)
        self.order = TopologicalSorter(imports)
        self.order.prepare()
        self.ready = []

    def take(self, slots):
        # Leave excess work here, outside the executor's FIFO. Newly
        # unblocked modules can then run before less urgent waiting work.
        for module in self.order.get_ready():
            heappush(self.ready, (-self.priority[module], module))
        return [heappop(self.ready)[1] for _ in range(min(slots, len(self.ready)))]

    def done(self, module):
        self.order.done(module)
