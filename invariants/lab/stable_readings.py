"""Decode labelled midpoint observations from rational error intervals.

Intervals are closed pairs (lo,hi) of rational numbers. The recovery
routine sees no exact values. Its two promises are realizability and a
common upper bound on finite one-column increments.
"""

from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from random import Random

from placed import (
    Radical,
    bits,
    check_certificate,
    decode_minor_table,
    frontier,
    midpoint,
    minor_table,
    profile,
    subsets,
)
from sympy import symbols


def convenient_scale(b):
    """A rational scale independent of the observation order."""
    if b < 0:
        raise ValueError("the bound must be nonnegative")
    return F(b - 1, b) if b >= 2 else F(1, 2)


def margin(k, b, q):
    q = F(q)
    if k < 1 or b < 0 or not 0 < q < 1:
        raise ValueError("require k positive, b nonnegative, and 0 < q < 1")

    def root(u):
        return Radical.sqrt(k * (k - 1 + u))

    inf = root(q**b) - root(0)
    if not b:
        return inf
    finite = root(q ** (b - 1)) - root(q**b)
    return finite if (finite - inf).sign() <= 0 else inf


def dimension_free(b, q):
    q = F(q)
    if not 0 < q < 1 or b < 0:
        raise ValueError("invalid parameters")
    return min(q**b, q ** (b - 1) * (1 - q)) / 2 if b else F(1, 2)


def decode_boxes(intervals, b, q):
    """Use the first-difference bound at every new label set."""
    q = F(q)
    if b < 0 or not 0 < q < 1 or not isinstance(b, int):
        raise ValueError("invalid valuation bound or scale")
    known = {0: 0}
    for S in sorted(intervals, key=lambda s: (s.bit_count(), s)):
        lo, hi = map(F, intervals[S])
        if S < 0 or lo > hi:
            raise ValueError("invalid mask or interval")
        if S == 0:
            if not lo <= 0 <= hi:
                raise ValueError("inconsistent empty-set reading")
            continue
        if (margin(S.bit_count(), b, q) - Radical.scalar(hi - lo)).sign() <= 0:
            raise ValueError("interval too wide for guaranteed recovery")
        if any(S ^ (1 << i) not in known for i in bits(S)):
            raise ValueError("missing immediate restriction")
        d = [known[S ^ (1 << i)] for i in bits(S)]

        def compare(order, S=S):
            return midpoint({**known, S: order}, S, q).value

        if None not in d:
            left = 0 if S.bit_count() == 1 else frontier(known, S)
            end = min(d) + b
            right = end + 1
            while left < right:
                mid = (left + right) // 2
                if (compare(mid) - Radical.scalar(hi)).sign() > 0:
                    left = mid + 1
                else:
                    right = mid
            order = left if left <= end else None
        else:
            order = None
        value = compare(order)
        if (value - Radical.scalar(lo)).sign() < 0 or (
            value - Radical.scalar(hi)
        ).sign() > 0:
            raise ValueError(f"no admissible completion at mask {S}")
        known[S] = order
    return known


def enclose(z, precision):
    """Outward round an exact radical with a specified number of binary places."""
    m = 1 << precision
    lo = hi = F(0)
    for c, r in z.terms:
        b = isqrt((r.numerator * m * m) // r.denominator)
        if c > 0:
            lo += c * b
            hi += c * (b + 1)
        else:
            lo += c * (b + 1)
            hi += c * b
    return lo / m, hi / m


def marginal_bound(delta):
    return max(
        [0]
        + [
            d - delta[s ^ (1 << i)]
            for s, d in delta.items()
            if d is not None
            for i in bits(s)
        ]
    )


def small_step(k, b):
    """Use q=(1-step)^2 for an isolated reading (Theorem B)."""
    if k < 1 or b < 0:
        raise ValueError("expected k positive and b nonnegative")
    return F(1, 8 * k * max(1, b) ** 2)


def single_reading(y, m, k, b):
    """Promise: y is within step/4 of the true value at the small scale."""
    if m < 1 or m > k:
        raise ValueError("expected 1 <= m <= k")
    step = small_step(k, b)
    if y < m - F(1, 4):
        return None
    return round((m - y) / step)


def one_example(M, t):
    delta = minor_table(M, t)
    b = marginal_bound(delta)
    mask = (1 << len(M[0])) - 1
    q = convenient_scale(b)
    vals = profile(delta, mask, q)
    assert decode_minor_table(vals, q) == delta
    boxes = {s: enclose(z, 18) for s, z in vals.items()}
    assert decode_boxes(boxes, b, q) == delta
    n = mask.bit_count()
    step = small_step(n, b)
    for s, z in profile(delta, mask, (1 - step) ** 2).items():
        if not s:
            continue
        lo, hi = enclose(z, 28)
        assert hi - lo <= step / 2
        for y in (hi - step / 4, lo + step / 4):
            assert single_reading(y, s.bit_count(), n, b) == delta[s]
    for k in range(1, mask.bit_count()):
        small = {s: box for s, box in boxes.items() if s.bit_count() <= k}
        assert decode_boxes(small, b, q) == {
            s: d for s, d in delta.items() if s in small
        }
    if mask:
        bad = dict(boxes)
        bad[mask] = (F(0), F(9999))
        try:
            decode_boxes(bad, b, q)
        except ValueError:
            pass
        else:
            raise AssertionError("uncertified wide interval accepted")
    return len(vals)


def sharp_tests():
    count = 0
    for k in range(1, 6):
        S = (1 << k) - 1
        d = {s: 0 for s in subsets(S, empty=True)}
        for q in (F(1, 3), F(1, 2), F(2, 3), F(3, 4)):
            values = []
            for h in (0, 1, 2, 3, 4, None):
                tab = {**d, S: h}
                cert = midpoint(tab, S, q)
                assert check_certificate(tab, S, q, cert)
                v = cert.value
                assert v == Radical.sqrt(k * (k - 1 + (0 if h is None else q**h)))
                values.append(v)
            for b in range(5):
                vals = [*values[: b + 1], values[-1]]
                distance = margin(k, b, q)
                gaps = [x - y for x, y in combinations(vals, 2)]
                assert distance in gaps and all(
                    (g - distance).sign() >= 0 for g in gaps
                )
                assert (distance - Radical.scalar(dimension_free(b, q))).sign() >= 0
                count += 1
    return count


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    t = symbols("t")
    cases = [
        [[0]],
        [[0, 0, 0]],
        [[1, t**2, t**3]],
        [[1, 1, 1], [0, t, t**2], [0, 0, t**4]],
        [[t, 1 + t, 2, 0], [t**2, t, 2 * t, 1], [0, t**2, 1 + t, t]],
        [[1, 1, 1, 1], [0, t, 2 * t, 3 * t], [0, 0, t**2, 7 * t**2]],
        [[1, 1, 1], [0, t**2, t**3], [0, 0, 0]],
        [[1, 1, 1, 1], [0, 0, 0, t], [t**3, 0, 0, 0], [0, t**3, 0, 0], [0, 0, t**3, 0]],
    ]
    rng = Random(718)
    cases += [
        [
            [rng.randrange(-3, 4) * t ** rng.randrange(4) for _ in range(3)]
            for _ in range(rng.randrange(1, 5))
        ]
        for _ in range(16)
    ]
    count = sum(one_example(M, t) for M in cases)
    print(
        f"Exact and interval round trips for {len(cases)} matrices, {count} readings."
    )
    print("Isolated decoding at two noise endpoints for all nonempty sets.")
    print(sharp_tests(), "sharp finite gap tests.")
    b, k = 4, 3
    q = convenient_scale(b)
    print("Example for order", k, "and increment bound", b, "at q =", q)
    print(
        "Exact margin", margin(k, b, q), "dimension-free margin", dimension_free(b, q)
    )


if __name__ == "__main__":
    main()
