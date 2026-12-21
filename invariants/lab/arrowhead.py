"""Exact Sturm-Tarski checks for the affine correlation family in affine-parity.tex."""

from __future__ import annotations

from fractions import Fraction
from math import prod
from sys import argv

from covariance import sign, sturm, variations, z
from sympy import Poly, Rational


def sample(m: int, real: int, positive: int):
    assert positive % 2 == real % 2 == 1 and 1 <= positive <= real <= 2 * m + 1
    good = (positive - 1) // 2
    indefinite = (real - positive) // 2
    nonreal = (2 * m + 1 - real) // 2
    a = Fraction(1, 2)
    b, c = [], []
    if indefinite:
        a = Fraction(19, 2)
        b.append(30)
        c.append(100)
        indefinite -= 1
    eps = Fraction(1, 10_000 * (m + 1) ** 2)
    for i in range(good):
        c.append(Fraction(i + 1, 10 * (m + 1)))
    for i in range(indefinite):
        c.append(97 + Fraction(i + 1, m + 1))
    for i in range(nonreal):
        c.append(50 + Fraction(i + 1, m + 1))
    b.extend([eps] * (m - len(b)))
    return Rational(a), list(map(Rational, b)), list(map(Rational, c))


def primitive(g):
    return g.clear_denoms(convert=True)[1].primitive()[1]


def equations(a, b, c):
    """Return primitive integer polynomials for F, d and the denominator root set."""
    assert len(b) == len(c) == len(set(c)) and min(c) > 0
    assert a > sum(u**2 / v for u, v in zip(b, c)) and all(u != 0 for u in b)
    linear = [Poly(z + v, z, domain="QQ") for v in c]
    q = prod(linear)
    h = q * q
    g = h * Poly(z + 1 - a, z, domain="QQ")
    for u, p in zip(b, linear):
        r = q.exquo(p).mul_ground(u)
        h -= r * r
        g += r * r * (p - 1)
    g, h, q = map(primitive, (g, h, q))
    assert g.degree() == 2 * len(b) + 1 and g.LC() > 0 and g.is_sqf
    assert g.gcd(q * h).degree() == 0
    return g, h, q


def query(g, h):
    """Sum of signs of h over real roots of square-free g, with gcd(g,h)=1."""
    # A positive multiple of the remainder of g' h modulo g.
    b = primitive((g.diff() * h).to_field().rem(g.to_field()))
    assert not b.is_zero
    a = g
    seq = [a, b]
    while b.degree() > 0:
        factor = -(sign(b.LC()) ** (a.degree() - b.degree() + 1))
        c = a.prem(b)
        assert not c.is_zero
        a, b = b, c.primitive()[1].mul_ground(factor)
        seq.append(b)
    return variations(seq, "-") - variations(seq, "+")


def count(a, b, c, check_index=False):
    g, d, q = equations(a, b, c)
    seq = sturm(g)
    r = variations(seq, "-") - variations(seq, "+")
    t = query(g, d)
    assert (r + t) % 2 == 0
    if check_index:
        # The numerator of the Hessian determinant sign on every real solution.
        index = q * g.diff() * (d if (len(b) + 1) % 2 else 1)
        total = query(g, index)
        split = query(g, index * d)
        assert total == split == 1
        # Direct independent check at real roots with disjoint rational intervals.
        pos = 0
        maxima = 0
        for (left, right), multiplicity in g.intervals(eps=Rational(1, 10**22)):
            assert multiplicity == 1 and left < right
            assert d.count_roots(left, right) == q.count_roots(left, right) == 0
            if d.eval(left) > 0:
                pos += 1
                k = sum(1 for x in c if left + x < 0)
                rising = g.eval(right) > 0
                if (k if rising else k - 1) == 0:
                    maxima += 1
        assert 1 <= maxima <= 2 and 2 * pos == r + t
    return r, (r + t) // 2


def test(m):
    tested = 0
    for r in range(1, 2 * m + 2, 2):
        for p in range(1, r + 1, 2):
            data = sample(m, r, p)
            assert count(*data, check_index=m <= 3) == (r, p)
            tested += 1
    print(
        "arrowhead dimension",
        m,
        "degree",
        2 * m + 1,
        "real and PD pairs",
        tested,
        flush=True,
    )


if __name__ == "__main__":
    for m in range(1, 13 if "--extended" in argv else 9):
        test(m)
