"""Tests for the effect of allowing different prices within a block of sheets.

Input is the table of least maximal minor orders indexed by subsets, for a
full lattice over a discrete valuation ring. Group labels are integers.
For every block B and every relative offset of the other blocks, compute
the rank of the possible leading rows subject to those vanishing orders.
At discount q, a negative weighted rank difference yields an explicit
choice of repetitions with a smaller reading than the block price bound.
Uses only Python integers and fractions. Enumeration is for small fibers.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import chain, combinations, pairwise, product
from math import gcd, lcm


def subsets(group):
    seq = sorted(group)
    for k in range(len(seq) + 1):
        for sub in combinations(seq, k):
            yield frozenset(sub)


def gaps(sizes, depth, g):
    """Integers ell_h=ceil(w_h-w_g). The conductor bounds suffice."""
    yield from product(
        *(range(1) if h == g else range(-depth, depth + 1) for h in range(len(sizes)))
    )


@dataclass(frozen=True)
class Failure:
    block: int
    offsets: tuple
    subset: frozenset
    # Coefficients of (block size) rank(subset) - (subset size) rank(block)
    # in order of increasing degree. Negativity gives the obstruction.
    polynomial: tuple


@dataclass(frozen=True)
class Certificate:
    counts: tuple
    prices: tuple
    competitor: tuple
    # Divide these bounds by the square root of the normalizing factor for
    # the exact block minimum and a strict upper bound on the action value.
    factor: Q
    block_value: Q
    upper_bound: Q


class BlockAction:
    """Columns labelled 0,...,n-1. The table is assumed to come from a lattice."""

    def __init__(self, groups, delta):
        self.groups = tuple(frozenset(G) for G in groups)
        self.sizes = tuple(map(len, self.groups))
        self.n = sum(self.sizes)
        self.labels = frozenset(range(self.n))
        if not self.groups or 0 in self.sizes or frozenset(chain(*self.groups)) != self.labels:
            raise ValueError("Expected a partition of consecutive labels starting at zero")
        self.of = {i: g for g, G in enumerate(self.groups) for i in G}
        if any(h < 0 or int(h) != h for h in delta.values()):
            raise ValueError("Expected nonnegative integral colengths")
        self.delta = {frozenset(S): int(h) for S, h in delta.items()}
        if len(self.delta) != 2**self.n or any(not S <= self.labels for S in self.delta):
            raise ValueError("Missing or extra subsets")
        self.depth = max(
            self.delta[self.labels] - self.delta[self.labels - {i}] for i in self.labels
        )

    def quotas(self):
        """Minimum determinant order for every tuple of block counts."""
        D = {}
        for S, d in self.delta.items():
            k = tuple(len(S & G) for G in self.groups)
            D[k] = min(D.get(k, d), d)
        return D

    def length(self, m):
        """Length of the projection of the lattice at integral precisions."""
        return max(sum(m[i] for i in S) - d for S, d in self.delta.items())

    def flag(self, g, ell):
        """Rank functions of the proper levels, before the guaranteed full level."""
        if ell[g] or len(ell) != len(self.groups):
            raise ValueError("The distinguished block must have offset zero")
        levels = []
        for j in range(self.depth):
            m = tuple(j + ell[self.of[i]] for i in range(self.n))
            old = self.length(m)
            levels.append(
                {
                    S: self.length(tuple(m[i] + (i in S) for i in range(self.n))) - old
                    for S in subsets(self.groups[g])
                }
            )
        return levels

    def inequalities(self):
        """Return signed rank differences as polynomials, including zero ones."""
        for g, G in enumerate(self.groups):
            if len(G) < 2:
                continue
            for ell in gaps(self.sizes, self.depth, g):
                levels = self.flag(g, ell)
                for S in subsets(G):
                    if 0 < len(S) < len(G):
                        coeffs = tuple(len(G) * r[S] - len(S) * r[G] for r in levels)
                        yield Failure(g, ell, S, coeffs)

    def obstruction(self, q):
        q = Q(q)
        if not 0 < q < 1:
            raise ValueError("Need 0 < q < 1")
        for test in self.inequalities():
            if sum(a * q**j for j, a in enumerate(test.polynomial)) < 0:
                return test
        return None

    def pivots(self, y, q):
        """Weighted Smith sum by the least determinant at each size."""
        q = Q(q)
        if len(y) != self.n or min(y) <= 0 or not 0 < q < 1:
            raise ValueError("Need positive prices and 0 < q < 1")
        best = [Q(0)] * (self.n + 1)
        for S, d in self.delta.items():
            term = q**d
            for i in S:
                term *= y[i]
            best[len(S)] = max(best[len(S)], term)
        return tuple(b / a for a, b in pairwise(best))

    def mass(self, y, q):
        return sum(self.pivots(y, q))

    def certify(self, q, failed=None):
        """Exhibit integer repetitions with a strict gap at the midpoint.

        Prices are multiplied by a common factor so the resulting values
        can be compared over Q. Recompute each mass from determinantal ideals.
        """
        q = Q(q)
        if not 0 < q < 1:
            raise ValueError("Need 0 < q < 1")
        if failed is None:
            failed = self.obstruction(q)
            if failed is None:
                return None
        g, ell, S = failed.block, failed.offsets, failed.subset
        H = self.groups[g] - S
        if not S or not H or not S <= self.groups[g] or ell[g]:
            raise ValueError("Expected a proper nonempty subset of the distinguished block")
        r = len(self.groups)
        block = tuple(
            (1 if h == g else q + (1 - q) * Q(h + 1, r + 1)) * q ** (-ell[h]) for h in range(r)
        )
        y = tuple(block[self.of[i]] for i in range(self.n))
        slopes = [Q(0)] * r
        # Distinct mantissas modulo powers of q identify the block of each pivot.
        for z in self.pivots(y, q):
            (h,) = [
                h for h, p in enumerate(block) if z / p in {q**j for j in range(self.depth + 1)}
            ]
            slopes[h] += z / block[h]
        counts = [a * p * p / m for p, a, m in zip(block, slopes, self.sizes)]
        scale = lcm(*(x.denominator for x in counts))
        ints = [int(scale * x) for x in counts]
        div = gcd(*ints)
        counts = tuple(i // div for i in ints)
        factor = Q(scale, div)

        # Actual optimum for restricted prices is sqrt(factor)*mass(y).
        # Both bounds below are scaled by sqrt(factor) again.
        def cost(z):
            return (
                factor * self.mass(z, q) + sum(counts[self.of[i]] / t for i, t in enumerate(z))
            ) / 2

        base = cost(y)
        assert base == factor * self.mass(y, q)
        direction = tuple(len(H) if i in S else -len(S) if i in H else 0 for i in range(self.n))
        ranks = self.flag(g, ell)
        coeffs = tuple(len(self.groups[g]) * t[S] - len(S) * t[self.groups[g]] for t in ranks)
        if sum(a * q**j for j, a in enumerate(coeffs)) >= 0:
            raise ValueError("This rank test does not prove a strict gap")
        step = Q(1, len(S) + 1)
        while True:
            z = tuple(t + step * d for t, d in zip(y, direction))
            upper = cost(z)
            if upper < base:
                return Certificate(counts, y, z, factor, base, upper)
            step /= 2


def example(circuit):
    """One dependent subset in degree one. All coordinates are free in degree two."""
    labels = range(3)
    delta = {S: max(0, len(S) - 1) + (set(circuit) <= S) for S in subsets(labels)}
    return BlockAction(({0, 1}, {2}), delta)


if __name__ == "__main__":
    first, second = example({0, 1, 2}), example({0, 2})
    assert first.quotas() == second.quotas()
    print("Common minimum valuations by quota", first.quotas())
    for model in (first, second):
        failure = model.obstruction(Q(1, 2))
        print("First failed rank inequality", failure)
        if failure:
            print("Strict midpoint certificate", model.certify(Q(1, 2), failure))
