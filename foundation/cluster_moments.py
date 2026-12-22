"""Finite examples of the arity gap on orders of conductor exponent two.

The two lists are the hidden cluster sizes. The observer sees one block.
The moment criterion applies only in the stated stable range. All interval
calculations for the one-reading witness use integer square roots.
"""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, isqrt


def moments(parts, k):
    """Ordinary data through k when each hidden size is at least 2k-1."""
    if k < 1 or not parts or min(parts) < 2 * k - 1:
        raise ValueError("Need k >= 1 and hidden sizes at least 2k-1")
    return len(parts), sum(parts), tuple(sum(m**j for m in parts) for j in range(2, k))


def coefficient(a):
    """Coefficient of the new power sum in the missing last rank at a+1."""
    if a < 2:
        raise ValueError("Use a >= 2")
    k = a + 1
    numerator = sum(
        (-1) ** (a - j) * comb(a, j) * (factorial(k) // factorial(j + 1)) for j in range(a + 1)
    )
    assert numerator % k == 1
    return Q(numerator, factorial(a))


def next_difference(left, right, k):
    """Difference (left minus right) in last multiplicity at arity k+1.

    Only the exactly-one-duplicate test is used at k+1. It suffices here
    that every hidden size is at least 2k.
    """
    if min(*left, *right) < 2 * k or moments(left, k) != moments(right, k):
        raise ValueError("Need agreeing lower moments and sizes at least 2k")
    gap = coefficient(k) * (sum(u**k for u in left) - sum(v**k for v in right))
    assert gap.denominator == 1
    return int(gap)


def anchored(parts, bits=64):
    """Interval for the one-block action at discount and placement 1/2."""
    *others, large = sorted(parts)
    if others and large < 3 * max(others):
        raise ValueError("Largest cluster must be at least three times every other")
    # First pivot on largest, then one in each remaining cluster.
    nums = Counter(n * (n + 1) for n in others)
    nums[large * (large + 3)] += 1
    scale = 1 << bits
    lo = hi = 0
    for n, c in nums.items():
        v = n * scale * scale
        a = isqrt(v)
        lo += c * a
        hi += c * (a + (a * a < v))
    return Q(lo, 2 * scale), Q(hi, 2 * scale)


def separation(left, right):
    """Refine to disjoint intervals, for lists with proven unequal values."""
    bits = 8
    while bits <= 4096:
        a, b = anchored(left, bits)
        c, d = anchored(right, bits)
        if b < c or d < a:
            return bits, a, b, c, d
        bits *= 2
    raise ArithmeticError("Intervals still overlap")


def difference_family(k):
    """A short signed polynomial z^(2k)(1-z)^k with an extra large part."""
    if k < 2:
        raise ValueError("Use k >= 2")
    return tuple(
        tuple(m for j in range(parity, k + 1, 2) for m in [2 * k + j] * comb(k, j)) + (9 * k,)
        for parity in (0, 1)
    )


def small_example():
    return (6, 9, 9, 30), (7, 7, 10, 30)


if __name__ == "__main__":
    for k, (A, B) in [(3, small_example()), *((j, difference_family(j)) for j in range(2, 10))]:
        bits, a, b, c, d = separation(A, B)
        print(
            f"k={k}, n={sum(A)}, last multiplicity difference at k+1 = {next_difference(A, B, k)}, interval bits={bits}, order={'<' if b < c else '>'}"
        )
