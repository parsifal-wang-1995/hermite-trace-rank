"""At one prime, compare the Newton faces with the real Sturm counts.

The code works with the actual score polynomial. Residual polynomials
are obtained from the lower Newton hull, then checked independently
against the predicted initial equations and Hermite counts.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import accumulate, pairwise, product

from covariance import counts, model, score
from sympy import nextprime


def quad(n: int, j: int, bit: int) -> tuple[int, int, int]:
    """Q in ascending order, multiplied by the denominator of delta."""
    h, p = n - j, j - 1
    u = 100 * n**2 if bit else p
    return (h + 1) * u, (2 * h + 1) * u - p, h * (u + 1)


def disc(q) -> int:
    c, b, a = q
    return b * b - 4 * a * c


def find_place(n: int) -> int:
    p = 2048 * n**2
    while True:
        p = int(nextprime(p))
        if all(
            pow(disc(quad(n, j, b)), (p - 1) // 2, p) == (1 if b else p - 1)
            and all(v % p for v in quad(n, j, b)[::2])
            for j, b in product(range(2, n), (0, 1))
        ):
            return p


def order_unit(x: int, p: int) -> tuple[int, int]:
    assert x
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v, x % p


def monic(xs, p):
    inv = pow(int(xs[-1]), -1, p)
    return tuple((int(x) * inv) % p for x in xs)


def newton(g, p):
    """Positive lower hull slopes of G(z) are the orders of 1/z."""
    points = {i: order_unit(int(c), p) for (i,), c in g.terms()}
    assert 0 in points
    hull = []
    for k in sorted(points):
        while len(hull) >= 2:
            i, j = hull[-2:]
            if (points[j][0] - points[i][0]) * (k - j) < (
                points[k][0] - points[j][0]
            ) * (j - i):
                break
            hull.pop()
        hull.append(k)
    faces = {}
    for i, j in pairwise(hull):
        h, rem = divmod(points[j][0] - points[i][0], j - i)
        assert h > 0 and rem == 0
        poly = [
            points[k][1]
            if k in points and points[k][0] == points[i][0] + (k - i) * h
            else 0
            for k in range(i, j + 1)
        ]
        assert len(poly) == 2 or (len(poly) == 3 and disc(poly) % p)
        faces[h] = monic(poly, p)
    return faces


def prediction(n, bits, p):
    m = len(bits) + 1
    faces = {}
    total = 1
    for j, b in enumerate(bits, 2):
        faces[4 * (j - 1)] = monic(quad(n, j, b), p)
        total = total * (1 + pow(100 * n**2 if b else j - 1, -1, p)) % p
    for i in range(m, n):
        faces[4 * i - 2] = monic((-(n - i) * (total if i == m else 1), i), p)
    for j in range(m + 1, n):
        faces[4 * (j - 1)] = monic((1 - j, n - j), p)
    return faces


def decode(squared: Fraction, n: int, p: int) -> int:
    """Given Z^2 alone at fixed n,p, count singleton slopes."""
    remaining = squared / (2 * n - 3)
    step, digits = 0, []
    while remaining:
        digit = int(remaining)
        assert digit in (0, 1)
        if digit:
            digits.append(step)
        step += 1
        remaining = (remaining - digit) * p**2
        assert step <= 8 * n**2
    assert len(digits) == 2 * n - 3
    gaps = [y - x for x, y in pairwise(digits)]
    return 1 + sum(gaps.count(x) == 1 for x in gaps)


def check(n: int, p: int, bits: tuple[int, ...], real=True):
    a, s = model(n, bits, Fraction(p**2 + 1, p))
    faces = newton(score(a, s), p)
    assert faces == prediction(n, bits, p)
    orders = sorted(t for t, q in faces.items() for _ in range(len(q) - 1))
    d = 2 * n - 3
    smith = list(accumulate(orders[:-1], initial=0))
    assert len(smith) == d
    squared = d * sum((Fraction(1, p ** (2 * x)) for x in smith), Fraction())
    pd = decode(squared, n, p)
    linear = sum(
        1 if len(q) == 2 else 2 * int(pow(disc(q), (p - 1) // 2, p) == 1)
        for q in faces.values()
    )
    rank = linear + 3 * ((d - linear) // 2)
    pair = (3 * d - 2 * rank, pd)
    assert pair == (d - 2 * (len(bits) - sum(bits)), d - 2 * len(bits))
    if real:
        assert counts(a, s) == (*pair, pd)
    return tuple(smith), rank, pair


def main() -> None:
    for n in range(2, 9):
        p = find_place(n)
        by_length, pairs = {}, set()
        total = 0
        for size in range(n - 1):
            for bits in product((0, 1), repeat=size):
                total += 1
                orders, rank, pair = check(
                    n, p, bits, real=(n <= 6 or sum(bits) in {0, size})
                )
                assert by_length.setdefault(size, orders) == orders
                pairs.add(pair)
                if n == 3:
                    print(
                        "  ratios", bits, "Smith", orders, "rank", rank, "counts", pair
                    )
        assert len(set(by_length.values())) == n - 1
        assert len(pairs) == n * (n - 1) // 2
        print(f"n={n}, p={p}, {total} polynomials, {len(pairs)} count pairs")


if __name__ == "__main__":
    main()
