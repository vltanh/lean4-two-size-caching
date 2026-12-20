"""The two-size caching reduction. All arrays use zero-based page identifiers."""

from dataclasses import dataclass
from itertools import product
from math import lcm


@dataclass
class Instance:
    sizes: list
    costs: list
    requests: list
    capacity: int
    budget: int
    guards: set
    snapshots: list
    positions: dict
    marks: list
    aligned: list


def coloring(n, edges):
    """Small-instance reference only."""
    for colors in product((1, 2, 3), repeat=n):
        if all(colors[u] != colors[v] for u, v in edges):
            return colors
    return None


def reduce_graph(n, edges, a=1, b=2, p=1, q=1):
    """The construction does not require a coloring."""
    assert n >= 1 and 1 <= a < b and min(p, q) >= 1
    edges = list(edges)
    assert all(0 <= u < n and 0 <= v < n and u != v for u, v in edges)
    width, M, L = 6 * n, 4 * n, lcm(p, q)
    U, V, C = b * M, b * (M - 1) + a, b * M + a + b
    tests = []
    for v in range(n):
        tests.extend(
            (6 * v + i - 1, 6 * v + 3 + j - 1) for i, j in ((3, 3), (3, 2), (2, 3))
        )
    for u, v in edges:
        tests.extend((6 * u + i - 1, 6 * v + i - 1) for i in (1, 2, 3))
    for v in range(n):
        tests.extend(
            (6 * v + i - 1, 6 * v + 3 + j - 1) for i, j in ((2, 1), (1, 2), (1, 1))
        )
    rows = [tuple(b if j % 3 != 2 else 0 for j in range(width))]
    neutral = (b,) * width
    for test in tests:
        rows.extend([neutral, tuple(a if j in test else b for j in range(width))])
    rows += [neutral, tuple(b if j % 3 != 0 else 0 for j in range(width))]
    sizes, costs, requests, guards = [], [], [], set()
    snapshots, positions, marks = [], {}, []
    aligned = [[] for _ in range(2 * n - 1)]
    active = [None] * width

    def new(size):
        page = len(sizes)
        sizes.append(size)
        costs.append(p if size == a else q)
        return page

    def mark(is_snapshot=False):
        small = sum(i is not None and sizes[i] == a for i in active)
        assert small <= 2
        limit = V if small == 2 else U
        marks.append((len(requests), limit, is_snapshot))
        if is_snapshot:
            snapshots.append(tuple(active))
        for _ in range(2):
            g, h = new(a if limit == U else b), new(b)
            guards.update((g, h))
            requests.extend((g, h, g, h))

    for r, row in enumerate(rows):
        for t in range(L):
            for j, size in enumerate(row):
                if snapshots and j and j % 3 == 0:
                    # Optional solver hint. The last mark began 8 requests ago.
                    # Take the cut just after the second request of its first group.
                    aligned[j // 3 - 1].append(len(requests) - 7)
                period = p if size == a else q
                if t % period:
                    continue
                if active[j] is not None:
                    requests.append(active[j])
                    active[j] = None
                    mark()
                if size:
                    idx = new(size)
                    positions[idx] = (r, j)
                    requests.append(idx)
                    active[j] = idx
                    mark()
            mark(True)
    for j, idx in enumerate(active):
        if idx is not None:
            requests.append(idx)
            active[j] = None
            mark()
    target = sum(costs[i] for i in guards) + M * len(snapshots)
    return Instance(
        sizes,
        costs,
        requests,
        C,
        2 * sum(costs) - target,
        guards,
        snapshots,
        positions,
        marks,
        aligned,
    )


def witness(instance, colors):
    last = max(r for r, j in instance.positions.values())
    keep = instance.guards.copy()
    for page, (r, j) in instance.positions.items():
        value = colors[j // 6]
        if (j // 3) % 2:
            value = 4 - value
        if r == 0 or r == last or (j % 3) + 1 != value:
            keep.add(page)
    return keep


def replay(instance, keep, forced):
    """Verify a proposed hit set using only raw request, size and cost data."""
    seen, cache = set(), set()
    cost, used, peak = 0, 0, 0
    for i in instance.requests:
        size = instance.sizes[i]
        if i in cache:
            cache.remove(i)
            used -= size
            continue
        cost += instance.costs[i]
        if forced or i in keep:
            peak = max(peak, used + size)
            assert used + size <= instance.capacity
        if i in keep:
            assert i not in seen
            cache.add(i)
            used += size
        seen.add(i)
    assert not cache and used == 0
    assert cost == 2 * sum(instance.costs) - sum(instance.costs[i] for i in keep)
    return cost, peak
