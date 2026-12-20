"""Reproducible finite checks. The general proof makes no use of the program."""

import csv
import sys
from itertools import combinations
from math import lcm

from reduction import coloring, reduce_graph, replay, witness
from solver import decide, endpoints


def cases():
    def complete(n):
        return list(combinations(range(n), 2))

    for n in [1, 2]:
        yield "K" + str(n), n, complete(n), (1, 2, 1, 1), False
    for sizes in [
        (1, 2, 1, 1),
        (1, 2, 1, 2),
        (2, 3, 2, 3),
        (1, 7, 3, 1),
        (100, 101, 1, 1),
    ]:
        for name, n, edges in [
            ("K3", 3, complete(3)),
            ("K4-e", 4, complete(4)[:-1]),
            ("K4", 4, complete(4)),
        ]:
            yield name, n, edges, sizes, True
    yield (
        "W6",
        6,
        [(i, (i + 1) % 5) for i in range(5)] + [(5, i) for i in range(5)],
        (1, 2, 1, 1),
        True,
    )
    yield (
        "W6-e",
        6,
        [(i, (i + 1) % 5) for i in range(5)] + [(5, i) for i in range(4)],
        (1, 2, 1, 1),
        True,
    )


def check_trace(data, n, m, a, b, p, q):
    """Check the page tally, marked cuts and block costs from the raw requests."""
    tests = 6 * n + 3 * m
    length = lcm(p, q)
    snapshots = (2 * tests + 3) * length
    heavy = 8 * n + (tests + 1) * 6 * n + tests * (6 * n - 2)
    pages = 2 * tests * (length // p) + heavy * (length // q)
    assert len(data.requests) == 2 * pages + 8 * (2 * pages + snapshots)
    assert len(data.requests) <= (108 * n + 8) * snapshots
    assert data.capacity == 4 * n * b + a + b
    assert len(data.snapshots) == snapshots and len(data.positions) == pages
    assert len(data.marks) == 2 * pages + snapshots
    assert data.budget == (
        2 * sum(data.costs)
        - sum(data.costs[i] for i in data.guards)
        - 4 * n * snapshots
    )
    endpoints(data.requests, len(data.sizes))
    active = [None] * (6 * n)
    seen = set()
    credits = [0] * len(data.sizes)
    cursor = index = 0
    for start, limit, snapshot in data.marks:
        if snapshot:
            assert start == cursor
            assert tuple(active) == data.snapshots[index]
            for page in active:
                if page is not None:
                    assert data.positions[page][0] == index // length
                    credits[page] += 1
            index += 1
        else:
            assert start == cursor + 1
            page = data.requests[cursor]
            col = data.positions[page][1]
            if active[col] is None:
                active[col] = page
            else:
                assert active[col] == page
                active[col] = None
        light = sum(i is not None and data.sizes[i] == a for i in active)
        assert light <= 2
        assert limit == 4 * n * b - (b - a if light == 2 else 0)
        for offset in (start, start + 4):
            g, h, g2, h2 = data.requests[offset : offset + 4]
            assert (g, h) == (g2, h2) and g != h and g not in seen and h not in seen
            assert (data.sizes[g], data.sizes[h]) == (b if light == 2 else a, b)
            seen.update((g, h))
        cursor = start + 8
    assert seen == data.guards and cursor == len(data.requests) and index == snapshots
    assert all(i is None for i in active)
    assert all(credits[i] == data.costs[i] for i in data.positions)
    assert all(
        s in (a, b) and c == (p if s == a else q)
        for s, c in zip(data.sizes, data.costs, strict=True)
    )


def main():
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        [
            "graph",
            "a",
            "b",
            "p",
            "q",
            "capacity",
            "requests",
            "budget",
            "colorable",
            "clique_presolve",
            "bypass_MILP",
            "forced_MILP",
            "forced_witness_peak",
        ]
    )
    for name, n, edges, params, bounds in cases():
        col = coloring(n, edges)
        graph_yes = col is not None
        instance = reduce_graph(n, edges, *params)
        check_trace(instance, n, len(edges), *params)
        peak = ""
        if graph_yes:
            keep = witness(instance, col)
            for forced in [False, True]:
                value, peak = replay(instance, keep, forced)
                assert value == instance.budget
        results = [decide(instance, forced, bounds) for forced in (False, True)]
        assert results == [graph_yes] * 2
        writer.writerow(
            [
                name,
                *params,
                instance.capacity,
                len(instance.requests),
                instance.budget,
                graph_yes,
                bounds,
                *results,
                peak,
            ]
        )
        sys.stdout.flush()


if __name__ == "__main__":
    main()
