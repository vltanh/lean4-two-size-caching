"""Parsimonious 3-CNF encoding for exact offline caching.

The signed counters use the input weights directly. The circuit size is
linear in the trace length for bounded sizes and costs.
"""

from itertools import product
from operator import and_, or_, xor


class Circuit:
    def __init__(self, count):
        # Literal 1 is true. Literals 2 through count+1 represent retention.
        self.count = count
        self.nvars = count + 1
        self.clauses = [(1,)]
        self.gates = []

    def gate(self, op, x, y):
        self.nvars += 1
        r = self.nvars
        self.gates.append((op, x, y, r))
        # For every input pattern require exactly its output.
        for a, b in product((False, True), repeat=2):
            self.clauses.append((-x if a else x, -y if b else y, r if op(a, b) else -r))
        return r

    def evaluate(self, bits):
        """Evaluate this unique gate extension and check all clauses."""
        assert len(bits) == self.count
        vals = [False, True] + list(bits)

        def lit(x):
            return vals[x] if x > 0 else not vals[-x]

        for op, x, y, r in self.gates:
            assert len(vals) == r
            vals.append(op(lit(x), lit(y)))
        return all(any(lit(x) for x in clause) for clause in self.clauses)

    def dimacs(self):
        yield f"p cnf {self.nvars} {len(self.clauses)}"
        for clause in self.clauses:
            yield " ".join(map(str, (*clause, 0)))

    @staticmethod
    def term(coef, x, width):
        return [x if (coef >> i) & 1 else -1 for i in range(width)]

    @staticmethod
    def extend(bits, width):
        assert len(bits) <= width
        return bits + [bits[-1]] * (width - len(bits))

    def add(self, a, b, subtract=False):
        assert len(a) == len(b)
        carry = 1 if subtract else -1
        result = []
        for x, y in zip(a, b):
            if subtract:
                y = -y
            v = self.gate(xor, x, y)
            result.append(self.gate(xor, v, carry))
            carry = self.gate(or_, self.gate(and_, x, y), self.gate(and_, v, carry))
        return result

    def leq(self, a, b):
        # a <= b iff b-a is nonnegative. One extra bit avoids overflow.
        w = max(len(a), len(b)) + 1
        return -self.add(self.extend(b, w), self.extend(a, w), True)[-1]

    def maximum(self, a, b):
        use_b = self.leq(a, b)
        return [
            self.gate(or_, self.gate(and_, -use_b, x), self.gate(and_, use_b, y))
            for x, y in zip(a, b)
        ]

    def tree(self, terms, need_peak):
        # An event (coef,x) means add coef if x is true and zero otherwise.
        terms = list(terms) or [(0, 1)]
        H = max(1, max(abs(c) for c, _ in terms))
        terms.extend([(0, 1)] * ((1 << (len(terms) - 1).bit_length()) - len(terms)))
        w = H.bit_length() + 1
        level = [
            (self.term(c, x, w), self.term(max(0, c), x, w) if need_peak else None)
            for c, x in terms
        ]
        while len(level) > 1:
            w += 1
            out = []
            for (s, p), (t, q) in zip(level[::2], level[1::2]):
                s = self.extend(s, w)
                total = self.add(s, self.extend(t, w))
                peak = None
                if need_peak:
                    alt = self.add(s, self.extend(q, w))
                    peak = self.maximum(self.extend(p, w), alt)
                out.append((total, peak))
            level = out
        return level[0]


def encode(requests, sizes, costs, capacity, budget, forced):
    """Return (circuit, gaps). Each gap is (previous time, next time, page).
    A gap's position j in the returned list corresponds to DIMACS variable 2+j.
    """
    assert capacity >= 0 and all(
        0 < sizes[i] <= capacity and costs[i] > 0 for i in requests
    )
    incoming, outgoing, last, gaps = {}, {}, {}, []
    for t, i in enumerate(requests):
        if i in last:
            incoming[t] = outgoing[last[i]] = 2 + len(gaps)
            gaps.append((last[i], t, i))
        last[i] = t
    c = Circuit(len(gaps))
    load = []
    for t, i in enumerate(requests):
        s = sizes[i]
        if t in incoming:
            load.append((-s, incoming[t]))
        if forced:
            load.extend(((s, 1), (-s, 1)))
        if t in outgoing:
            load.append((s, outgoing[t]))
    _, peak = c.tree(load, True)
    limit = min(capacity, sum(sizes[i] for i in requests))
    cap_word = c.term(limit, 1, limit.bit_length() + 1)
    c.clauses.append((c.leq(peak, cap_word),))
    target = max(0, sum(costs[i] for i in requests) - budget)
    if target > sum(costs[i] for _, _, i in gaps):
        c.clauses.append((-1,))
    else:
        saved, _ = c.tree(
            ((costs[i], 2 + j) for j, (_, _, i) in enumerate(gaps)), False
        )
        c.clauses.append((c.leq(c.term(target, 1, target.bit_length() + 1), saved),))
    return c, gaps
