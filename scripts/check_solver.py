"""Cross-check the generic decision MILP on short traces by physical cache states."""

from itertools import combinations
from random import Random
from types import SimpleNamespace

from solver import decide


def optimum(data, forced):
    """Minimize charges while explicitly enumerating all subsets after service."""
    best = {frozenset(): 0}
    for x in data.requests:
        nxt = {}
        for old, charge in best.items():
            new_charge = charge + (x not in old) * data.costs[x]
            others = old - {x}
            for k in range(1 + len(others)):
                for group in combinations(others, k):
                    kept = frozenset(group)
                    room = data.capacity - sum(data.sizes[j] for j in group)
                    fits = room >= data.sizes[x]
                    # With bypass a missed request can be served outside the cache.
                    if fits or (not forced and x not in old):
                        nxt[kept] = min(nxt.get(kept, new_charge), new_charge)
                    if fits:
                        with_x = kept | {x}
                        nxt[with_x] = min(nxt.get(with_x, new_charge), new_charge)
        best = nxt
    return min(best.values())


def main():
    rng = Random(147)
    cases = [([2, 1], [2, 1], [0, 1, 1, 0], 2)]
    for _ in range(99):
        n = rng.randint(2, 6)
        sizes = [rng.randint(1, 4) for i in range(n)]
        costs = [rng.randint(1, 5) for i in range(n)]
        req = list(range(n)) * 2
        rng.shuffle(req)
        cases.append((sizes, costs, req, rng.randint(max(sizes), sum(sizes))))
    different = 0
    for sizes, costs, req, C in cases:
        data = SimpleNamespace(sizes=sizes, costs=costs, requests=req, capacity=C)
        answers = []
        for forced in (False, True):
            data.budget = optimum(data, forced)
            answers.append(data.budget)
            assert decide(data, forced, use_bounds=False)
            data.budget -= 1
            assert not decide(data, forced, use_bounds=False)
        different += answers[0] != answers[1]
    assert different > 0
    print(
        len(cases),
        "traces,",
        4 * len(cases),
        "decisions,",
        different,
        "traces with distinct policy optima. All matched.",
    )


if __name__ == "__main__":
    main()
