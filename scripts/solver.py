"""A generic decision MILP on the raw trace, with optional checked clique bounds."""

from itertools import accumulate

import numpy as np
from reduction import replay
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix


def cardinality(weights, capacity):
    """Maximum number that can fit in one cut, by taking the cheapest sizes."""
    return sum(v <= capacity for v in accumulate(sorted(weights)))


def endpoints(requests, n):
    first, last = [-1] * n, [-1] * n
    for t, i in enumerate(requests):
        if first[i] == -1:
            first[i] = t
        else:
            assert last[i] == -1
            last[i] = t
    assert all(0 <= l < r for l, r in zip(first, last))
    return first, last


def clique_bounds(sizes, costs, requests, capacity, target, families):
    """Check objective upper bounds on raw trace cuts (no knowledge of colors).
    Each family distributes at most cost[i] units of i to cliques containing i.
    The remaining units have the trivial individual upper bound 1.
    Tightness forces all pages contributing individual units.
    """
    fixed, tight = set(), {}
    for cuts in families:
        active, remaining, bound = set(), costs[:], 0
        assert len(set(cuts)) == len(cuts)
        cuts = set(cuts)
        for t, i in enumerate(requests):
            active.symmetric_difference_update((i,))
            if t in cuts:
                cuts.remove(t)
                k = cardinality([sizes[j] for j in active], capacity)
                bound += k
                for j in active:
                    remaining[j] -= 1
                    assert remaining[j] >= 0
                tight[t] = k
        assert not cuts and bound + sum(remaining) == target
        fixed.update(j for j, v in enumerate(remaining) if v)
    return fixed, tight


def decide(data, forced, use_bounds=True, seconds=90):
    # All input to the MILP is derived from the literal trace. With bounds,
    # the only extra information supplied consists of lists of cut indices.
    sizes, costs, req, C = data.sizes, data.costs, data.requests, data.capacity
    n = len(sizes)
    first, last = endpoints(req, n)
    target = 2 * sum(costs) - data.budget
    families = (
        [[t + delta for t, _, snap in data.marks if snap] for delta in (1, 5)]
        if use_bounds
        else []
    )
    if use_bounds:
        families.extend(data.aligned)
    fixed, tight = clique_bounds(sizes, costs, req, C, target, families)
    ids = {i: j for j, i in enumerate(i for i in range(n) if i not in fixed)}
    weights = [costs[i] for i in ids]
    d = len(ids)
    target -= sum(costs[i] for i in fixed)
    active, rows, equalities, held, nhold = set(), {}, {}, 0, 0

    def constrain(bound):
        key = tuple(sorted(ids[i] for i in active))
        bound -= held
        if key not in rows or rows[key] > bound:
            rows[key] = bound

    for t, i in enumerate(req):
        if t == last[i]:
            if i in fixed:
                held -= sizes[i]
                nhold -= 1
            else:
                active.remove(i)
        if forced:
            constrain(C - sizes[i])
        if t == first[i]:
            if i in fixed:
                held += sizes[i]
                nhold += 1
            else:
                active.add(i)
            constrain(C)
        if t in tight:
            key = tuple(sorted(ids[j] for j in active))
            rhs = tight[t] - nhold
            previous = equalities.setdefault(key, rhs)
            assert previous == rhs
    assert not active and held == 0
    val, col, ptr, lower, upper = [], [], [0], [], []
    coef = [sizes[i] for i in ids]

    def row(key, values, lb, ub):
        lower.append(lb)
        upper.append(ub)
        col.extend(key)
        val.extend(values)
        ptr.append(len(val))

    for key, bound in rows.items():
        values = [coef[j] for j in key]
        if sum(values) <= bound:
            continue
        row(key, values, -np.inf, bound)
        if len(set(values)) > 1 or key in equalities:
            k = cardinality(values, bound)
            lb = equalities.pop(key, -np.inf)
            row(key, [1] * len(key), lb, k if lb == -np.inf else min(lb, k))
    for key, rhs in equalities.items():
        row(key, [1] * len(key), rhs, rhs)
    row(range(d), weights, target, np.inf)
    A = csr_matrix((val, col, ptr), shape=(len(upper), d))
    ans = milp(
        np.zeros(d),
        integrality=np.ones(d),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, lower, upper),
        options={"mip_rel_gap": 0.0, "time_limit": float(seconds)},
    )
    if ans.status == 2:
        return False
    if not ans.success:
        raise RuntimeError(ans.message)
    keep = fixed | {i for i, j in ids.items() if ans.x[j] > 0.5}
    assert replay(data, keep, forced)[0] <= data.budget
    return True
