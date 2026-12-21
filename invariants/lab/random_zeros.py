"""Rational recovery from a random divisibility test and from local zeta values.

Examples
--------
python3 lab/random_zeros.py
python3 lab/random_zeros.py 2 37/56
python3 lab/random_zeros.py 5 25/31

All counts use exact arithmetic. The enumeration modulo Q^h treats
prime Q only. The Smith-list identities work for any integer Q >= 2.
"""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from placed import bits, decode_minor_table, profile, subsets
from sympy import Matrix


def repunit(q: int, r: int) -> int:
    return (q ** (r + 1) - 1) // (q - 1)


def tail_cost(orders: tuple[int, ...], h: int) -> int:
    return sum(max(0, h - j) for j in orders)


def series(q: int, orders: tuple[int, ...], t: F) -> F:
    """Tail generating function including h=0."""
    if q < 2 or not 0 < t < 1 or any(x < 0 for x in orders):
        raise ValueError("Require Q >= 2, 0 < t < 1 and nonnegative orders")
    H = max(orders, default=0)
    return sum(t**h / q ** tail_cost(orders, h) for h in range(H)) + (
        t**H / q ** tail_cost(orders, H) / (1 - t / q ** len(orders))
    )


def moment(q: int, orders: tuple[int, ...], t: F) -> F:
    """Integral of the bilinear form to power s where t=q^(-s)."""
    return (q - 1) / (q - t) * (1 - (1 - t) * series(q, orders, t)) / t


def probability(q: int, orders: tuple[int, ...]) -> F:
    t = F(1, q)
    return (1 - t) * series(q, orders, t)


def rank_from_denominator(q: int, p: F) -> int:
    if q < 2 or not 1 - F(1, q) < p <= 1:
        raise ValueError("Probability outside the allowed interval")
    den = p.denominator
    while (g := gcd(den, q)) > 1:
        den //= g
    r, d = 0, 1
    while d < den:
        d = 1 + q * d
        r += 1
    if d != den:
        raise ValueError("Prime-to-Q denominator is not a repunit")
    return r


def decode(q: int, p: F) -> tuple[int, ...]:
    """Invert the fraction without a depth or rank bound.

    The affine digit shift has only finitely many possible denominators
    for rational input. Reject a cycle without the terminal rank.
    """
    r = rank_from_denominator(q, p)
    x = p
    c = F(q - 1, q)
    orders = []
    seen = set()
    while x not in seen:
        seen.add(x)
        y = (x - c) * q
        j = 0
        while 0 < y <= c and j < r:
            j += 1
            y *= q
        if not c < y <= 1 or j < len(orders):
            break
        orders.extend([len(seen) - 1] * (j - len(orders)))
        if j == r:
            if y == F(q**r, repunit(q, r)):
                return tuple(orders)
            break
        x = y
    raise ValueError("The digits do not represent a finite Smith list")


def list_tests():
    count = 0
    for q in (2, 3, 4, 5, 8, 9, 11):
        samples = [
            s for r in range(6) for s in combinations_with_replacement(range(7), r)
        ]
        samples.sort(key=lambda s: tuple(sum(a <= h for a in s) for h in range(7)))
        for s in samples:
            p = probability(q, s)
            assert rank_from_denominator(q, p) == len(s)
            assert decode(q, p) == s
            assert p == 1 - F(q + 1, q * q) * moment(q, s, F(1, q))
            count += 1
        for t in (F(1, 37), F(1, q), F(2, 3), F(999, 1000)):
            prev = None
            for s in samples:
                val = moment(q, s, t)
                if prev is not None:
                    old, before = prev
                    h = next(
                        i
                        for i in range(7)
                        if sum(j <= i for j in old) != sum(j <= i for j in s)
                    )
                    a = sum(j <= h for j in old)
                    c = (q - 1) / (q - t) * t**h / q ** (tail_cost(old, h) + a)
                    assert 0 < c * (1 - t) * (1 - 1 / (q - t)) <= val - before <= c
                prev = s, val
    for q, s in [(2, (0, 1, 2, 2, 80)), (9, (12,) * 20), (13, (0, 0, 20, 131))]:
        assert decode(q, probability(q, s)) == s
    assert decode(3, F(11, 12)) == (1,)
    for q, p in [(2, F(1, 2)), (2, F(3, 5)), (5, F(17, 19)), (3, F(25, 36))]:
        try:
            decode(q, p)
        except ValueError:
            continue
        raise AssertionError((q, p))
    print(
        f"{count} Smith lists, seven residue sizes, four rational t values and separation bounds OK"
    )


def order(a: int, q: int) -> int:
    if not a:
        raise ValueError("Zero has infinite order")
    e = 0
    while a % q == 0:
        e += 1
        a //= q
    return e


def minors(rows: list[list[int]], p: int) -> dict[int, int | None]:
    A = Matrix(rows)
    out = {0: 0}
    for mask in range(1, 1 << A.cols):
        cols = list(bits(mask))
        vals = [
            order(x, p)
            for I in combinations(range(A.rows), len(cols))
            if (x := int(A.extract(I, cols).det()))
        ]
        out[mask] = min(vals, default=None)
    return out


def smith(delta: dict[int, int | None], mask: int) -> tuple[int, ...]:
    cost = {0: 0}
    for a in subsets(mask):
        if (d := delta[a]) is not None:
            i = a.bit_count()
            cost[i] = min(d, cost.get(i, d))
    return tuple(cost[j] - cost[j - 1] for j in range(1, len(cost)))


def check_matrix(rows: list[list[int]], p: int, H: int):
    n = len(rows[0])
    allmask = (1 << n) - 1
    delta = minors(rows, p)
    orders = {s: smith(delta, s) for s in delta}
    # Independently enumerate all uniform input vectors and the resulting
    # joint valuation cells. Truncate each individual valuation at H.
    hist = Counter()
    for c in product(range(p**H), repeat=len(rows)):
        values = [sum(u * x for u, x in zip(c, col)) % p**H for col in zip(*rows)]
        hist[tuple(order(x, p) if x else H for x in values)] += 1
    for levels in product(range(H + 1), repeat=n):
        ways = sum(k for a, k in hist.items() if all(x >= y for x, y in zip(a, levels)))
        L = max(
            sum(levels[i] for i in bits(s)) - d
            for s, d in delta.items()
            if d is not None
        )
        assert ways * p**L == hist.total()
    for s, alphas in orders.items():
        assert tuple(sorted(alphas)) == alphas
        for h in range(H + 1):
            L = tail_cost(alphas, h)
            ways = sum(k for a, k in hist.items() if all(a[i] >= h for i in bits(s)))
            assert ways * p**L == hist.total()
    # Convert each probability, with no access to the input matrix, and
    # then compare to the independent arithmetic midpoint solver.
    readings = {s: probability(p, a) for s, a in orders.items()}
    recovered = {}
    for s, prob in readings.items():
        a = decode(p, prob)
        recovered[s] = sum(a) if len(a) == s.bit_count() else None
    assert recovered == delta
    for k in range(n + 1):
        placed = profile(delta, allmask, F(1, p), k)
        assert decode_minor_table(placed, F(1, p)) == {
            s: d for s, d in recovered.items() if s.bit_count() <= k
        }
    return len(hist), (H + 1) ** n, readings


def check_examples():
    for h, p, I in [
        (0, F(4, 7), F(4, 7)),
        (1, F(9, 14), F(10, 21)),
        (2, F(37, 56), F(19, 42)),
    ]:
        s = (0, h)
        assert probability(2, s) == p and moment(2, s, F(1, 2)) == I
    for u, d, r in [(F(2), 2, 2), (F(4), 2, 0), (F(9, 4), 1, 1)]:
        # Multiplication by x in the basis (1,x) of x^2 - 3x + u.
        X = Matrix([[0, -u], [1, 3]])
        assert X**2 - 3 * X + u * Matrix.eye(2) == Matrix.zeros(2)
        H = Matrix(2, 2, lambda i, j, X=X: (X ** (i + j)).trace())
        B = Matrix(2, 2, lambda i, j, X=X: (X ** (i + j))[1, 0])
        assert H.rank() == d and B.det() == -1
        assert (2 if H.det() > 0 else 1 if H.det() == 0 else 0) == r
        for matrix, prob in ((H, F(25, 31) if d == 2 else F(5, 6)), (B, F(25, 31))):
            data = minors((4 * matrix).tolist(), 5)
            assert probability(5, smith(data, 3)) == prob
    print("Two-sheet contact and Hermite trace versus coefficient pairing OK")
    for rows, q, h in [
        ([[1, 1], [0, 4]], 2, 4),
        ([[1, 1, 1], [0, 3, 6], [0, 9, 36]], 3, 2),
        ([[1, 1, 1], [0, 2, 4]], 2, 4),
        ([[2, 0, 0, 2], [0, 4, 0, 4]], 2, 3),
        ([[1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 4, 4]], 2, 3),
        ([[1, 2, 0], [5, 0, 10]], 5, 2),
        ([[0, 0], [0, 0]], 2, 3),
    ]:
        cells, tests, res = check_matrix(rows, q, h)
        print(
            f"Q={q}, precision {h}, {cells} cells, {tests} mixed tests, P(all)={res[max(res)]}"
        )


def main():
    if len(sys.argv) == 3:
        q, p = int(sys.argv[1]), F(sys.argv[2])
        orders = decode(q, p)
        print("rank", len(orders), "finite Smith orders", orders)
    elif len(sys.argv) == 1:
        list_tests()
        check_examples()
    else:
        raise SystemExit("Use python3 lab/random_zeros.py [Q probability]")


if __name__ == "__main__":
    main()
