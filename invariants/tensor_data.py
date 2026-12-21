"""Exact finite calculations for the multiplication and evaluation notes.

Integer ranks below use the proved formula for a separable scalar action
over an infinite field. This is not a procedure for general tensor rank.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import factorial, gcd, lcm, prod
from operator import index

import sympy as sp


def profile(multiplicities, k=1):
    """For each geometric point supply (local length, is_real).

    Nonreal points must be included in conjugate pairs, counted separately.
    The module tensor power is over the reduced algebra (k=0 allowed).
    Returns complex rank, real rank, and the moment for the real points.
    """
    k = index(k)
    entries = [(index(m), b) for m, b in multiplicities]
    if k < 0 or any(m < 1 or not isinstance(b, bool) for m, b in entries):
        raise ValueError("Supply a nonnegative power and positive local lengths")
    if any(v % 2 for v in Counter(m for m, b in entries if not b).values()):
        raise ValueError("The nonreal multiplicities must come in pairs")
    length = sum(m**k for m, b in entries)
    real = sum(m**k for m, b in entries if b)
    return length, (3 * length - real) // 2, real


def recover_histogram(degree, ranks):
    """Invert the two sets of power moments over the real and complex fields."""
    d = index(degree)
    ranks = list(ranks)
    if d < 1 or len(ranks) != d:
        raise ValueError("Expected one rank pair for each power 0,...,degree-1")
    V = sp.Matrix(d, d, lambda i, j: (j + 1) ** i)
    answers = V.inv() * sp.Matrix(
        [[index(x), 3 * index(x) - 2 * index(y)] for x, y in ranks]
    )
    if any(not n.is_Integer or n < 0 for n in answers):
        raise ValueError("Not a nonnegative integral histogram")
    both = [(int(s), int(r)) for s, r in answers.tolist()]
    if sum((j + 1) * s for j, (s, r) in enumerate(both)) != d or any(
        r > s or (s - r) % 2 for s, r in both
    ):
        raise ValueError("Inconsistent geometric and real counts")
    return {j + 1: sr for j, sr in enumerate(both) if sr[0]}


def permutation_type(perm):
    """Cycle lengths of a permutation of 0,...,d-1, in descending order."""
    if sorted(perm) != list(range(len(perm))):
        raise ValueError("Expected a permutation")
    remaining = set(range(len(perm)))
    types = []
    while remaining:
        j = min(remaining)
        count = 0
        while j in remaining:
            remaining.remove(j)
            count += 1
            j = perm[j]
        types.append(count)
    return tuple(sorted(types, reverse=True))


def cycle_law(group):
    """The argument is a full finite permutation group, not just generators."""
    G = list(group)
    if not G or any(len(g) != len(G[0]) for g in G):
        raise ValueError("Supply a nonempty group of a common permutation degree")
    return {c: Q(n, len(G)) for c, n in Counter(map(permutation_type, G)).items()}


def _exact_int(z):
    if Q(z).denominator != 1:
        raise ValueError("A computed orbit number is not integral")
    return int(z)


def power_rank(law, k):
    """CP rank of a grouped ground-field power in the etale case."""
    k = index(k)
    if not law or k < 0:
        raise ValueError("Missing permutation law or negative power")
    d = sum(next(iter(law)))
    orbits = sum(weight * typ.count(1) ** k for typ, weight in law.items())
    return 2 * d**k - _exact_int(orbits)


def partitions(n, bound=None):
    """Enumerate integer partitions, in descending lexicographic order."""
    if not n:
        yield ()
        return
    for i in range(min(n, n if bound is None else bound), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


@cache
def fixed_partitions(capacities, cycles):
    """Number of labeled boxes of given sizes filled by whole, distinct cycles."""
    if not cycles:
        return int(not any(capacities))
    first = cycles[0]
    ways = 0
    for j, b in enumerate(capacities):
        if b >= first:
            rest = capacities[:j] + (b - first,) + capacities[j + 1 :]
            ways += fixed_partitions(tuple(sorted(rest, reverse=True)), cycles[1:])
    return ways


def resolvent_ranks(law):
    """Ranks for the ordered set-partition algebras of a d-point system."""
    d = sum(next(iter(law)))

    def rank(shape):
        n = factorial(d) // prod(map(factorial, shape))
        o = sum(p * fixed_partitions(shape, typ) for typ, p in law.items())
        return 2 * n - _exact_int(o)

    return {shape: rank(shape) for shape in partitions(d)}


def invert_resolvents(d, ranks):
    """Recover a cycle distribution by triangular substitution."""
    law = {}
    for shape in sorted(partitions(d), key=len, reverse=True):
        n = factorial(d) // prod(map(factorial, shape))
        z = 2 * n - ranks[shape]
        z -= sum(p * fixed_partitions(shape, typ) for typ, p in law.items())
        p = Q(z) / fixed_partitions(shape, shape)
        if p < 0:
            raise ValueError("Inconsistent rank data")
        if p:
            law[shape] = p
    if sum(law.values()) != 1:
        raise ValueError("Not a probability law")
    return law


def tame_slopes(cycles):
    """Geometric ramification indices. Repeat an index f times for residue degree f."""
    if not cycles or any(index(e) < 1 for e in cycles):
        raise ValueError("Positive cycle lengths are needed")
    return tuple(sorted(Q(j, e) for e in cycles for j in range(e)))


def recover_cycles(slopes):
    """Count occurrences of 1/e, then subtract proper multiples, largest first."""
    vals = Counter(map(Q, slopes))
    d = sum(vals.values())
    counts = {}
    for e in range(d, 0, -1):
        candidate = vals[Q(1, e) if e > 1 else 0]
        candidate -= sum(counts[j] for j in range(2 * e, d + 1, e))
        if candidate < 0:
            raise ValueError("Incompatible tame slopes")
        counts[e] = candidate
    ans = tuple(sorted(e for e, n in counts.items() for _ in range(n)))
    if not ans or Counter(tame_slopes(ans)) != vals:
        raise ValueError("Incompatible tame slopes")
    return ans


def product_cycles(A, B):
    """Orbit lengths for the diagonal action of a cyclic group on a product."""
    return tuple(sorted(lcm(a, b) for a in A for b in B for _ in range(gcd(a, b))))


def normalization_orders(cycles, k):
    """Histogram of Smith orders of the kth integral inclusion in the tame case."""
    k = index(k)
    if k < 1:
        raise ValueError("Use a positive tensor power")
    slopes = Counter(tame_slopes(cycles))
    sums = Counter({Q(0): 1})
    for _ in range(k):
        next_sums = Counter()
        for x, n in sums.items():
            for y, m in slopes.items():
                next_sums[x + y] += n * m
        sums = next_sums
    out = Counter()
    for z, n in sums.items():
        out[int(z)] += n
    return dict(sorted(out.items()))


def recover_depths(slopes):
    """For one normalized geometric branch, recover its homogeneous cluster tree.

    Returns pairs (number of clusters, valuation of contact) at the levels
    where new distances occur. This inverts differences by divisor recursion.
    """
    s = sorted(map(Q, slopes))
    if not s or s[0] != 0:
        raise ValueError("A normalized local block starts at zero")
    n = len(s)
    prev = 1
    depth = Q(0)
    increments = {}
    levels = []
    for j in range(1, n):
        change = s[j] - s[j - 1] - sum(v for m, v in increments.items() if j % m == 0)
        if change < 0 or (change and (n % j or j % prev)):
            raise ValueError("Not a homogeneous nested cluster pattern")
        if change:
            depth += change
            increments[j] = change
            levels.append((j, depth))
            prev = j
    if n > 1 and (not levels or levels[0][0] != 1):
        raise ValueError("Expected one residue branch")
    return levels
