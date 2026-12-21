"""Exact Sturm checks of the fixed Gaussian covariance pencil.

A is the identity, B=diag(a), S=diag(s). A solution with direction z
has y=sum_i s_i/(z+a_i)/n and x=zy. All inputs are rational.
"""

from __future__ import annotations

import sys
from collections import Counter
from itertools import pairwise, product
from math import prod

from sympy import Poly, Rational, Symbol, oo

z = Symbol("z")


def score(a, s) -> Poly:
    """Primitive integral profile polynomial. A nonzero scalar is immaterial."""
    assert len(a) == len(s) and min(s) > 0 and len(set(a)) == len(a)
    n = len(a)
    linear = [Poly(z + Rational(i), z, domain="QQ") for i in a]
    d = prod(linear)
    h = sum((d.exquo(p).to_field().mul_ground(c) for p, c in zip(linear, s)), d.zero)
    g = (n - 1) * h * d.diff() - n * h.diff() * d
    assert not g.is_zero and g.gcd(d * h).degree() == 0
    return g.clear_denoms(convert=True)[1].primitive()[1]


def sign(q) -> int:
    return 1 if q > 0 else -1 if q < 0 else 0


def sturm(g: Poly):
    """Positive rescalings of the usual sequence keep all coefficients integral."""
    a, b = g, g.diff()
    seq = [a, b]
    while b.degree() > 0:
        factor = -(sign(b.LC()) ** (a.degree() - b.degree() + 1))
        c = a.prem(b)
        assert not c.is_zero, "score has a multiple root"
        a, b = b, c.primitive()[1].mul_ground(factor)
        seq.append(b)
    return seq


def variations(seq, bound):
    if bound == "-":
        vals = [sign(g.LC()) * (-1) ** g.degree() for g in seq]
    elif bound == "+":
        vals = [sign(g.LC()) for g in seq]
    else:
        vals = [sign(g.eval(bound)) for g in seq]
    vals = [x for x in vals if x]
    return sum(a != b for a, b in pairwise(vals))


def counts(a, s, crosscheck=False) -> tuple[int, int, int]:
    g = score(a, s)
    assert g.degree() == 2 * len(a) - 3, "check projective infinity separately"
    seq = sturm(g)
    u, v, w, x, y = (variations(seq, b) for b in ("-", -max(a), -min(a), 0, "+"))
    if crosscheck:
        assert u - y == g.count_roots()
        assert v - w == g.count_roots(-max(a), -min(a))
    return u - y, u - v + w - y, x - y


def model(n: int, bits: tuple[int, ...], scale=None):
    """The first m=len(bits)+1 coordinates form the cluster.

    A 1 produces two additional real indefinite roots, a 0 no real roots.
    """
    assert 0 <= len(bits) <= n - 2
    m = len(bits) + 1
    b = scale or 2048 * n**2
    a = [b ** (4 * i) for i in range(n)]
    c = [Rational(1)]
    for p, bit in enumerate(bits, 1):
        c.append(sum(c) / (100 * n**2 if bit else p))
    s = [x * b ** (2 * (m - 1)) for x in c] + [b ** (2 * i) for i in range(m, n)]
    return a, s


def test(n: int, all_patterns=False) -> None:
    results = Counter()
    for m in range(1, n):
        assignments = (
            product((0, 1), repeat=m - 1)
            if all_patterns
            else ((1,) * j + (0,) * (m - 1 - j) for j in range(m))
        )
        for bits in assignments:
            a, s = model(n, bits)
            count = counts(a, s)
            pd = 2 * (n - m) - 1
            assert count == (pd + 2 * sum(bits), pd, pd), (n, bits, count)
            results[count[:2]] += 1
    assert len(results) == n * (n - 1) // 2
    print(
        f"n={n}, B={2048 * n * n}, {len(results)} count pairs, {results.total()} exact checks"
    )


def three_observations() -> None:
    """The pencil diag(x,x+y,y) and every score solution from page 2."""
    d = z * (z + 1)
    for (a, b, c), pair, expected in (
        ((1, 1, 1), (1, 1), -(z - 1) * (2 * z**2 + 3 * z + 2)),
        ((18, 1, 1), (3, 1), -2 * (z**3 - 8 * z**2 - 26 * z - 18)),
        ((1, 9, 1), (3, 3), -(z - 2) * (z - 1) * (2 * z - 1)),
    ):
        h = a * (z + 1) + b * z + c * d
        g = Poly(2 * d.diff(z) * h - 3 * d * h.diff(z), z)
        assert g == Poly(expected, z)
        assert g.gcd(Poly(d * h, z)).degree() == 0
        assert g.is_sqf
        seq = sturm(g)
        assert (g.count_roots(), g.count_roots(0, oo)) == pair
        assert variations(seq, "-") - variations(seq, "+") == pair[0]
        assert variations(seq, 0) - variations(seq, "+") == pair[1]
    assert Poly(z**3 - 8 * z**2 - 26 * z - 18, z).discriminant() == 564
    for z0 in (Rational(1, 2), 1, 2):
        t = h.subs(z, z0) / (3 * d.subs(z, z0))
        x, y = z0 * t, t
        assert min(x, y) > 0
        grad = [s / v**2 - 1 / v for s, v in zip((1, 9, 1), (x, x + y, y))]
        assert grad[0] + grad[1] == grad[2] + grad[1] == 0
    print("Hand example: (real, positive definite) = (1,1), (3,1), (3,3)")


def main() -> None:
    three_observations()
    for n in range(2, 13 if "--extended" in sys.argv else 9):
        test(n, all_patterns=n <= 6)


if __name__ == "__main__":
    main()
