"""Monic univariate realizations of finite real sign profiles.

The coefficients are evaluated at arbitrary nonzero rational parameters.
The family is given by arithmetic operations. Every square-root pair is
eliminated by an exact norm. No floating-point roots are used. For the
full symmetric deformation we check a small symbolic instance.
"""

from __future__ import annotations

from fractions import Fraction as Q
from math import comb, prod

from chamber_profiles import affine, bill, minimum, profile
from sympy import QQ, Poly, Rational, symbols

X = symbols("x")


def equations(m, face):
    """Independent parity checks with right hand sides for a binary flat."""
    assert face and affine(face)
    pivot = {}
    result = []
    for a in range(1, 1 << m):
        b = {(a & x).bit_count() % 2 for x in face}
        if len(b) != 1:
            continue
        r = a
        while r:
            j = r.bit_length()
            if j not in pivot:
                pivot[j] = r
                result.append((a, b.pop()))
                break
            r ^= pivot[j]
    assert len(face) << len(result) == 1 << m
    return result


def norm(coef, u):
    """Product of p(X+sqrt(u)) and p(X-sqrt(u)) in ascending order."""
    n = len(coef)
    even, odd = [0] * n, [0] * n
    for k, c in enumerate(coef):
        for i in range(k + 1):
            out = odd if i & 1 else even
            out[k - i] += comb(k, i) * c * (u ** (i // 2))
    ans = [0] * (2 * n - 1)
    for i in range(n):
        for j in range(n):
            ans[i + j] += even[i] * even[j] - u * odd[i] * odd[j]
    return ans


def block(t, face, center):
    """One block of a family which is separable at every real torus point."""
    coef = [-center, 1]
    shrink = Q(1)
    for a, b in equations(len(t), face):
        g = (-1) ** b * prod(x for i, x in enumerate(t) if a & (1 << i))
        c = shrink / (1 + g * g)
        coef = norm(coef, c * c * g)
        shrink = c * g * g / (4 * (1 + g * g))
    return Poly.from_list([Rational(x) for x in reversed(coef)], X, domain=QQ)


def polynomial(t, blocks, pairs=0):
    """Rational coefficients on the torus. The paper clears denominators globally."""
    if not all(t) or pairs < 0:
        raise ValueError(
            "Use nonzero rational parameters and a nonnegative number of pairs."
        )
    t = tuple(map(Q, t))
    factors = [block(t, f, 5 * (i + 1)) for i, f in enumerate(blocks)]
    factors.extend(
        Poly((X - 5 * (len(blocks) + i + 1)) ** 2 + 1, X, domain=QQ)
        for i in range(pairs)
    )
    return prod(factors, start=Poly(1, X, domain=QQ))


def signs(m, code, amplitudes=None):
    if amplitudes is None:
        amplitudes = (1,) * m
    return [(-a if code >> j & 1 else a) for j, a in enumerate(amplitudes)]


def check_profile(m, blocks, pairs=0):
    expected = profile(m, blocks)
    for i, target in enumerate(expected):
        p = polynomial(signs(m, i), blocks, pairs)
        assert p.is_monic and p.TC() and p.degree() == bill(m, blocks) + 2 * pairs
        assert p.is_sqf and len(p.intervals()) == target, (i, target)
    print(
        "degree",
        bill(m, blocks) + 2 * pairs,
        "verified counts at the",
        1 << m,
        "unit sign vectors",
        expected,
        flush=True,
    )


def four_cycle_cases():
    """A few small inertia classes, with no design theorem used in the test."""
    for m in (4, 5, 6):
        region = {a for a in range(1 << m) if a.bit_count() == 2}
        d, cover = minimum(m, region)
        count = {4: 2, 5: 3, 6: 5}[m]
        assert len(cover) == count and d == (1 << (m - 2)) * count
        print("Two negative eigenvalues, matrix size", m, "degree", d)


def symmetrize(p, t, primes):
    """One symbolic instance of the interpolation in the full-monodromy proof.

    Return the small interpolation parameter as a quotient instead of
    expanding the final polynomial. Here t is the parameter varying in
    the complex line. The input p has polynomial coefficients on this line.
    """
    from sympy import discriminant, expand, invert

    v = symbols("v")
    n = p.degree()
    orders = list(dict.fromkeys([n, n - 1, 2]))
    assert n >= 3 and len(orders) == len(primes)
    mods = [t**2 + a for a in primes]
    h = prod(mods)
    target = X**n
    for g, k in zip(mods, orders):
        u = prod(f**2 for f in mods if f != g)
        z = invert(u, g**2, t)
        base = (X**k + g) * prod(X - i for i in range(1, n - k + 1))
        target += u * z * (base - X**n)
    poly = Poly(target, X)
    q = Poly.from_list(
        [
            Poly(a, t, domain=QQ).rem(Poly(h**2, t, domain=QQ)).as_expr()
            for a in poly.all_coeffs()
        ],
        X,
    )
    for g, k in zip(mods, orders):
        base = (X**k + g) * prod(X - i for i in range(1, n - k + 1))
        assert all(
            Poly(c, t, domain=QQ).rem(Poly(g**2, t, domain=QQ)).is_zero
            for c in Poly(q.as_expr() - base, X).all_coeffs()
        )
    line = p.as_expr() + v * (q.as_expr() - p.as_expr())
    delta = Poly(discriminant(line, X) * line.subs(X, 0), v)
    first = Poly(delta.nth(0), t, domain=QQ)
    assert first.gcd(Poly(h, t, domain=QQ)).degree() == 0
    # The numerator and denominator yield an exact globally safe perturbation.
    a = first.as_expr()
    w = 1 + sum(1 + delta.nth(k) ** 2 for k in range(1, delta.degree() + 1))
    lam = a**2 / (a**2 + h**2 * w**2)
    assert Poly(expand(q.LC()), t).as_expr() == 1
    return line, v, lam


def symmetric_example():
    # A one-parameter family with roots center +/- sqrt(a) +/- sqrt(b).
    # On the real torus sqrt(abs(a)) is at least four times sqrt(b).
    t = symbols("t")
    a = 16 * t * (1 + t * t) ** 2
    b = t**4
    center = 8 * (1 + t * t) ** 2
    p = Poly(((X - center) ** 2 - a - b) ** 2 - 4 * a * b, X)
    line, v, lam = symmetrize(p, t, (2, 3, 5))
    for z in (-5, -1, 1, 7):
        r = Poly(line.subs(t, z).subs(v, lam.subs(t, z)), X)
        assert r.is_monic and r.TC() and r.is_sqf
        assert len(r.intervals()) == (4 if z > 0 else 0)
    print(
        "Degree-four symbolic deformation, congruences for cycles of length 4, 3 and 2 verified."
    )


def main():
    for last in (28, 29):
        m = 5
        region = (0, 1, 2, 3, 4, 8, 16, last)
        d, cover = minimum(m, region)
        check_profile(m, cover)
        for i in (last, 0, 31):
            p = polynomial(signs(m, i, [Q(3, 7), Q(5, 2), Q(1, 9), Q(7, 3), 2]), cover)
            assert p.degree() == d and p.is_sqf
            assert len(p.intervals()) == profile(m, cover)[i]
    check_profile(2, [frozenset([0])], 2)
    four_cycle_cases()
    symmetric_example()


if __name__ == "__main__":
    main()
