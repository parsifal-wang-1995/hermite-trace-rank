"""Exact arithmetic for the sparse and local examples."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm
from operator import index


def check(observed, expected, name):
    if observed != expected:
        raise AssertionError(f"{name}: got {observed!r}, expected {expected!r}")


def print_fractions(values):
    return "(" + ", ".join(map(str, values)) + ")"


def partitions(n, bound=None):
    """Enumerate integer partitions, in descending lexicographic order."""
    if not n:
        yield ()
        return
    for i in range(min(n, n if bound is None else bound), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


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
