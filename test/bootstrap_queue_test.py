"""Dependency, scheduling and failure behavior without timing assumptions."""
from graphlib import CycleError
from bootstrap_queue import BuildQueue, priorities

# The small dependency unlocks a large compilation. When it finishes,
# the newly ready job must be able to overtake a waiting leaf.
imports = {'leaf': (), 'medium': (), 'base': (), 'large': ('base',),
           'root': ('large', 'medium')}
sizes = {'leaf': 2, 'medium': 4, 'base': 1, 'large': 12, 'root': 1}
assert priorities(imports, sizes) == dict(base=26, large=21, root=5, medium=13, leaf=6)
queue = BuildQueue(imports, sizes)
assert queue.take(2) == ['base', 'medium']
queue.done('base')
assert queue.take(1) == ['large']
queue.done('large')
assert queue.take(1) == ['leaf']
queue.done('medium')
assert queue.take(1) == ['root']
queue.done('root')
queue.done('leaf')
assert not queue.take(8)

# A failed module never calls done. Independent work must still drain.
queue = BuildQueue(imports, sizes)
assert queue.take(1) == ['base']
assert queue.take(8) == ['medium', 'leaf']
queue.done('leaf')
queue.done('medium')
assert not queue.take(8)

assert not BuildQueue({}, {}).take(8)
assert BuildQueue({'b': (), 'a': ()}, {'b': 1, 'a': 1}).take(1) == ['a']
try:
    BuildQueue({'a': ('b',), 'b': ('a',)}, {'a': 1, 'b': 1})
except CycleError:
    pass
else:
    raise AssertionError('accepted a cyclic import graph')

# Repeated implicit imports represent one job. A costly leaf can
# outrank a longer chain of tiny modules.
queue = BuildQueue({'base': (), 'next': ('base', 'base'), 'leaf': ()},
                   {'base': 1, 'next': 1, 'leaf': 40})
assert queue.take(1) == ['leaf']
queue.done('leaf')
assert queue.take(1) == ['base']
queue.done('base')
assert queue.take(2) == ['next']
queue.done('next')
assert not queue.take(2)
