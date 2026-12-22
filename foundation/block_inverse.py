"""Recover conditional minimum-norm distributions and all shifted block lists.

The plan needs only the block sizes and an upper bound on the conductor.
It fixes one discount and one interior placement, and uses positive integer
counts. Given certified intervals for the scalar answers, the decoder rejects
ambiguity and returns the unique compatible distributions under the theorem's
model. Exhaustive enumeration is intended only for small fibers.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, pairwise, product
from math import isqrt, lcm

from block_actions import gaps


@dataclass(frozen=True)
class Query:
    counts: tuple
    scale: int

    @classmethod
    def at(cls, z, p):
        scale = lcm(*(v.denominator for v in z))
        return cls(tuple(int(v * scale) ** p for v in z), scale)

    def normalized(self, answers):
        lo, hi = map(Q, answers[self.counts])
        if not 0 <= lo <= hi:
            raise ValueError("Expected nonnegative ordered intervals")
        return lo / self.scale, hi / self.scale


@dataclass(frozen=True)
class Difference:
    block: int
    offsets: tuple
    plus: Query
    minus: Query
    step: Q

    def interval(self, answers):
        a, b = self.plus.normalized(answers)
        c, d = self.minus.normalized(answers)
        return (a - d) / self.step, (b - c) / self.step


def enclose(u, p, bits):
    """Enclose u^(1-1/p) with dyadic endpoints of width at most 2^(-bits)."""
    if not 0 <= u <= 1:
        raise ValueError("Expected a share in [0,1]")
    scale = 1 << bits
    target = Q(u) ** (p - 1) * scale**p
    top, bot = target.as_integer_ratio()
    lo = 0
    hi = scale + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**p * bot <= top:
            lo = mid
        else:
            hi = mid
    return Q(lo, scale), Q(lo + (lo**p * bot < top), scale)


def spectra(size, depth, base):
    """Each plateau is an average over exactly its number of entries."""
    powers = tuple(Q(1, base**k) for k in range(depth + 1))

    @cache
    def means(r):
        return sorted({sum(x) / r for x in combinations_with_replacement(powers, r)})

    def generate(k, last):
        if k == 0:
            yield ()
        for r in range(1, k + 1):
            for value in means(r):
                if value > last:
                    for tail in generate(k - r, value):
                        yield (value,) * r + tail

    yield from generate(size, Q(0))


def power_sum(values, p, bits):
    bounds = [enclose(x, p, bits) for x in values]
    return sum(a for a, _ in bounds), sum(b for _, b in bounds)


@dataclass(frozen=True)
class Plan:
    sizes: tuple
    depth: int
    base: int
    prime: int
    differences: tuple

    @property
    def queries(self):
        return sorted({x.counts for d in self.differences for x in (d.plus, d.minus)})

    def recover(self, answers, bits=64):
        """Input maps integer count tuples to two endpoints each. No label data."""

        @cache
        def menu(m):
            return [(power_sum(s, self.prime, bits), s) for s in spectra(m, self.depth, self.base)]

        result = {}
        for d in self.differences:
            low, high = d.interval(answers)
            chosen = [s for (a, b), s in menu(self.sizes[d.block]) if a <= high and b >= low]
            if not chosen:
                raise ValueError(f"No compatible distribution at {d.block, d.offsets}")
            if len(chosen) > 1:
                raise ArithmeticError(f"Need finer intervals at {d.block, d.offsets}")
            result[d.block, d.offsets] = chosen[0]
        return Inverse(self, result)


def make_plan(sizes, depth, base=None):
    """Preselect the common prime and all repetitions without a matrix."""
    sizes = tuple(sizes)
    if not sizes or any(type(m) is not int or m < 1 for m in sizes):
        raise ValueError("Block sizes must be positive integers")
    if type(depth) is not int or depth < 0:
        raise ValueError("Need a nonnegative depth")
    if base is None:
        base = max(sizes) + 1
    if type(base) is not int or base <= max(sizes):
        raise ValueError("Base must exceed every block size")
    n = len(sizes)
    step = Q(base - 1, 2 * n * base)
    # Give g mantissa one or one minus a step. All other mantissas
    # are further down by at least one step, strictly above 1/base.
    lows = tuple(1 - 2 * j * step for j in range(1, n))

    # Check the circular gaps without computing logarithms.
    def smallest_ratio(top):
        points = sorted((*lows, top))
        return min(b / a for a, b in pairwise([*points, base * points[0]]))

    ratio = min(smallest_ratio(Q(1)), smallest_ratio(1 - step))
    p = 2
    while (
        2**p <= max(sizes) ** 2 * base**depth
        or ratio**p <= base**depth
        or any(p % h == 0 for h in range(2, isqrt(p) + 1))
    ):
        p += 1
    tests = []
    for g in range(n):
        others = iter(lows)
        factors = [Q(1) if i == g else next(others) for i in range(n)]
        for ell in gaps(sizes, depth, g):
            z = [v * Q(base) ** l for v, l in zip(factors, ell, strict=True)]
            plus = Query.at(z, p)
            z[g] -= step
            tests.append(Difference(g, ell, plus, Query.at(z, p), step))
    return Plan(sizes, depth, base, p, tuple(tests))


@dataclass(frozen=True)
class Inverse:
    plan: Plan
    distributions: dict

    @property
    def balanced(self):
        return all(len(set(s)) == 1 for s in self.distributions.values())

    def orders(self, g, ell):
        """Pivot levels contributing to block g at the corresponding shifts."""
        C = self.plan.depth
        b = self.plan.base
        ell = tuple(max(-C, min(h, C)) for h in ell)
        value = sum(self.distributions[g, ell]) * b**C
        if value.denominator != 1:
            raise ValueError("Nonintegral digit string")
        k = value.numerator
        levels = []
        for j in range(C, -1, -1):
            k, r = divmod(k, b)
            levels.extend([j] * r)
        if k or len(levels) != self.plan.sizes[g]:
            raise ValueError("Invalid pivot multiplicity")
        return tuple(reversed(levels))

    def lengths(self):
        """All truncations on the box, with all paths checked."""
        sizes = self.plan.sizes
        H = {(0,) * len(sizes): 0}
        for v in product(range(self.plan.depth + 1), repeat=len(sizes)):
            for g, j in enumerate(v):
                if j == 0:
                    continue
                u = tuple(t - (h == g) for h, t in enumerate(v))
                orders = self.orders(g, [t - (j - 1) for t in u])
                value = H[u] + sum(x < j for x in orders)
                if H.setdefault(v, value) != value:
                    raise ValueError("Inconsistent length increments")
        return H

    def quotas(self):
        """Discrete conjugate on the box. Shifted Smith lists follow at any price."""
        H = self.lengths()
        return {
            k: max(sum(i * j for i, j in zip(k, v, strict=True)) - h for v, h in H.items())
            for k in product(*(range(m + 1) for m in self.plan.sizes))
        }

    def smith(self, shifts):
        if len(shifts) != len(self.plan.sizes):
            raise ValueError("Need one shift per block")
        best = [None] * (1 + sum(self.plan.sizes))
        for k, v in self.quotas().items():
            d = v - sum(i * Q(h) for i, h in zip(k, shifts, strict=True))
            if best[sum(k)] is None or d < best[sum(k)]:
                best[sum(k)] = d
        return tuple(b - a for a, b in pairwise(best))
