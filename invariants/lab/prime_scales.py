"""Exact selection and decoding at the ordinary prime normalization.

The fast test compares the actual square classes of all positive slopes.
The optional, stronger exclusion test is the one used by the counting proof.
Everything in this module uses only the Python standard library.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Iterable, Iterator
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt

Radicals = dict[int, F]


def primes_after(n: int) -> Iterator[int]:
    p = max(n + 1, 2)
    while True:
        if all(p % d for d in range(2, isqrt(p) + 1)):
            yield p
        p += 1


@lru_cache(maxsize=65536)
def split_square(m: int) -> tuple[int, int]:
    """Return squarefree d and positive y such that m = d y²."""
    if m < 1:
        raise ValueError("Expected a positive integer")
    d, y, f = 1, 1, 2
    while f * f <= m:
        if m % f == 0:
            m //= f
            if m % f == 0:
                m //= f
                y *= f
                continue
            d *= f
        f = 3 if f == 2 else f + 2
    return d * m, y


def positive_slopes(n: int) -> Iterator[F]:
    for m in range(1, n + 1):
        for a in range(1, m + 1):
            if gcd(a, m) == 1:
                yield F(a, m)


def term(b: F, p: int) -> tuple[int, F]:
    """sqrt(b+(1-b)/p²) as a rational times a squarefree radical."""
    if not 0 <= b <= 1 or p < 2:
        raise ValueError("Slope must be in [0,1] and scale at least two")
    a, m = b.numerator, b.denominator
    d, k = split_square(m * (a * p**2 + m - a))
    return d, F(k, m * p)


def classes(n: int, p: int) -> dict[int, tuple[F, F]] | None:
    table = {}
    for slope in positive_slopes(n):
        d, coefficient = term(slope, p)
        if d in table:
            return None
        table[d] = slope, coefficient
    return table


def exceptional(n: int, p: int) -> bool:
    """Equivalent to the finite witness predicate Windows.Exceptional."""
    return any(
        split_square(a * p**2 + b)[0] <= n**4
        for a in range(1, n + 1)
        for b in range(1, n + 1)
    )


def first_scale(n: int, *, coarse: bool = False) -> int:
    """First prime above n passing the specified sufficient test."""
    if n < 1:
        raise ValueError("n must be positive")
    for p in primes_after(n):
        if coarse:
            if not exceptional(n, p):
                return p
        elif classes(n, p) is not None:
            return p
    raise ArithmeticError("Exhausted the prime sequence")


def measure(slopes: Iterable[F], p: int) -> Radicals:
    reading = {}
    for b in slopes:
        d, c = term(b, p)
        reading[d] = reading.get(d, F(0)) + c
    return reading


def decode(reading: Radicals, n: int, p: int) -> Counter[F]:
    """Recover slopes from a rational linear combination of radicals."""
    table = classes(n, p)
    if p <= n or table is None:
        raise ValueError("This scale fails the sufficient separation test")
    if not reading.keys() <= table.keys() or any(v < 0 for v in reading.values()):
        raise ValueError("Invalid radical expansion for these parameters")
    count: Counter[F] = Counter()
    for d, c in reading.items():
        if d == 1:
            digits = p * c
            if digits.denominator != 1:
                raise ValueError("Invalid rational part")
            count[F(1)], count[F(0)] = divmod(int(digits), p)
        else:
            b, weight = table[d]
            multiplicity = c / weight
            if multiplicity.denominator != 1:
                raise ValueError("Nonintegral multiplicity")
            count[b] = int(multiplicity)
    if count.total() > n:
        raise ValueError("The decoded list exceeds the given bound")
    return +count


def fixed_scale_collision(p: int) -> tuple[Counter[F], Counter[F]]:
    """Two different principal profiles of the same size and rank."""
    if p < 2:
        raise ValueError("p must be at least two")
    m = 25 * (p + 1)
    b = [F(j * (10 + (p - 1) * j), m) for j in range(5)]
    return Counter({b[1]: m, b[3]: 3 * m}), Counter({b[2]: 3 * m, b[4]: m})


def main() -> None:
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "bounds", type=int, nargs="*", default=[2, 3, 5, 8, 12, 16, 24, 32]
    )
    parser.add_argument("--coarse", action="store_true")
    args = parser.parse_args()
    print("bound  positive slopes  first passing prime  coarse test")
    for n in args.bounds:
        p = first_scale(n)
        table = classes(n, p)
        assert table is not None
        extra = str(first_scale(n, coarse=True)) if args.coarse else "skipped"
        print(f"{n:5}  {len(table):15}  {p:19}  {extra:>11}")
    sample = [F(0), F(1), F(1, 2), F(1, 2), F(2, 3), F(2, 3), F(2, 3)]
    p = first_scale(len(sample))
    r = measure(sample, p)
    recovered = decode(r, len(sample), p)
    assert recovered == Counter(sample)
    print(
        f"Round trip at p={p} gives",
        " ".join(str(b) for b in sorted(recovered.elements())),
    )
    for p in (2, 3, 4, 5, 7, 11, 31, 37, 97):
        left, right = fixed_scale_collision(p)
        assert left != right and left.total() == right.total() == 100 * (p + 1)
        assert sum(left.elements()) == sum(right.elements())
        assert measure(left.elements(), p) == measure(right.elements(), p)
    print("Nine equal-size, equal-rank collisions verified.")


if __name__ == "__main__":
    main()
