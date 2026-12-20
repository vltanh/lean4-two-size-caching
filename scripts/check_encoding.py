"""Compare gate evaluation and clause satisfaction to literal cache replay."""

from itertools import product
from random import Random

from encode import encode


def reference(req, sizes, costs, C, forced, gaps, bits):
    keep = {l for take, (l, _, _) in zip(bits, gaps) if take}
    cache = set()
    charge = 0
    for t, x in enumerate(req):
        if x not in cache:
            charge += costs[x]
            if forced or t in keep:
                cache.add(x)
        if sum(sizes[i] for i in cache) > C:
            return None
        if t not in keep:
            cache.discard(x)
    return charge


def main():
    rng = Random(810)
    cases = [
        ([], [1], [1], 1),
        ([0, 1, 1, 0], [2, 1], [2, 1], 2),
        ([0, 0, 1, 0, 1, 0], [2, 3], [3, 7], 3),
        ([0] * 7, [1], [1], 1),
    ]
    for i in range(56):
        k = rng.randint(1, 4)
        s = [rng.randint(1, 9) for _ in range(k)]
        c = [rng.randint(1, 11) for _ in range(k)]
        r = [rng.randrange(k) for _ in range(rng.randint(1, 7))]
        cases.append((r, s, c, rng.randint(max(s), sum(s))))
    tested = 0
    for r, s, c, C in cases:
        for forced in (False, True):
            _, gaps = encode(r, s, c, C, 0, forced)
            values = {
                bits: reference(r, s, c, C, forced, gaps, bits)
                for bits in product((False, True), repeat=len(gaps))
            }
            opt = min(v for v in values.values() if v is not None)
            for budget in (opt - 1, opt, sum(c[x] for x in r)):
                circuit, ordering = encode(r, s, c, C, budget, forced)
                assert gaps == ordering
                assert all(1 <= len(cl) <= 3 for cl in circuit.clauses)
                for bits, value in values.items():
                    assert circuit.evaluate(bits) == (
                        value is not None and value <= budget
                    )
                    tested += 1
    print(
        len(cases),
        "traces,",
        tested,
        "assignments across policies and budgets. All matched.",
    )


if __name__ == "__main__":
    main()
